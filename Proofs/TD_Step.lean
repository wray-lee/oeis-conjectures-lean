import Proofs.TD_Coprime
import Proofs.EJC_28_3_P12_Long_M2

/-!
# r38 TD：乘子步（paper Lemma 5 的步进恒等式与 δ 分类）

`qTD` 版的 `(step)`：`Q'_N = {ε if N∈T'} ⊎ {v·d0 : v∈Q_N}`。
`sc_step`：`sc(T(bm,r')) = sc(T(m,r)) + (1 + [q0=c])`，
`q0 = r'/m`，`r' = b*r+d0`。`inTD_shift`/`mem_qTD_snoc`/
`qTD_step_mem`/`qTD_lift_iff` 为纯算术，已证（仿 Long_M2
`inT_shift`/`mem_qT_snoc`/`qT_lift_iff` 与 RS_Step）；
`sc_step` 已证。数值探针 `lean/bp/numeric.py` 第 9 节。
-/

namespace TD

open EJC28P12

/-- `occTD` 版的 `inT_shift`：末位数字与模数/商同步提升。 -/
lemma inTD_shift (b M R m r d0 u : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    ((b * u + d0) % (m * b) = b * r + d0 ∧ occTD b ((b * u + d0) / (m * b)) % M = R) ↔
      (u % m = r ∧ occTD b (u / m) % M = R) := by
  have hu : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  have hb0 : (0:ℕ) < b := by omega
  constructor
  · rintro ⟨hres, hchi⟩
    have hval : b * u + d0 = b * (m * (u / m) + u % m) + d0 :=
      congrArg (fun z : ℕ => b * z + d0) hu
    rw [hval, shift_mod b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hres
    have hval' : b * u + d0 = b * (m * (u / m) + u % m) + d0 := hval
    rw [hval', shift_div b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hchi
    have hs : u % m = r := by
      have h2 : b * (u % m) = b * r := Nat.add_right_cancel hres
      exact Nat.eq_of_mul_eq_mul_left hb0 h2
    exact ⟨hs, hchi⟩
  · rintro ⟨hres, hchi⟩
    have hurew : u = m * (u / m) + r := by omega
    have h1 : b * u + d0 = b * (m * (u / m) + r) + d0 := congrArg (fun z : ℕ => b * z + d0) hurew
    constructor
    · rw [h1, shift_mod b m (u / m) r d0 hm hr hd0]
    · rw [h1, shift_div b m (u / m) r d0 hm hr hd0, hchi]

/-- `occTD` 版的 `mem_qT_snoc`。 -/
lemma mem_qTD_snoc (b M R m r d0 N : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (v : List (Fin b)) :
    v ++ [⟨d0, hd0⟩] ∈ qTD b M R (m * b) (b * r + d0) N ↔
      v ∈ qTD b M R m r N := by
  rw [mem_qTD_iff, mem_qTD_iff, List.length_append, List.length_singleton,
    val_append_singleton, pow_succ]
  have h1 : N * (b ^ v.length * b) + (val b v * b + (⟨d0, hd0⟩ : Fin b).val) =
      b * (N * b ^ v.length + val b v) + d0 := by simp; ring
  rw [h1]
  exact inTD_shift b M R m r d0 (N * b ^ v.length + val b v) hb hm hr hd0

lemma qTD_step_mem (b M R m r d0 N : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (w : List (Fin b)) :
    w ∈ qTD b M R (m * b) (b * r + d0) N ↔
      (w = [] ∧ (N % (m * b) = b * r + d0 ∧ occTD b (N / (m * b)) % M = R)) ∨
      (∃ v, w = v ++ [⟨d0, hd0⟩] ∧ v ∈ qTD b M R m r N) := by
  constructor
  · intro hw
    by_cases hnil : w = []
    · subst hnil
      refine Or.inl ⟨rfl, ?_⟩
      have h := (qTD_nil_mem b M R (m * b) (b * r + d0) N).1 hw
      exact h
    · obtain ⟨v, d, rfl⟩ := exists_append_singleton w hnil
      have hmod : (N * b ^ (v ++ [d]).length + val b (v ++ [d])) % (m * b) = b * r + d0 :=
        hw.1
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
        have h2 : (b * r + d0) % b = d0 := by
          rw [Nat.add_comm (b * r) d0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
        rw [h2] at h
        exact h.symm
      have hdEq : d = ⟨d0, hd0⟩ := Fin.ext hlast
      subst d
      apply Or.inr
      refine ⟨v, rfl, ?_⟩
      exact (mem_qTD_snoc b M R m r d0 N hb hm hr hd0 v).1 hw
  · rintro (⟨rfl, hN⟩ | ⟨v, rfl, hv⟩)
    · apply (qTD_nil_mem b M R (m * b) (b * r + d0) N).2
      exact hN
    · exact (mem_qTD_snoc b M R m r d0 N hb hm hr hd0 v).2 hv

/-- TD 版 `qT_lift_iff`：大模同商 ⟺ 小模同商 ∧ 空词成员（t 位）同。 -/
lemma qTD_lift_iff (b M R m r d0 N N' : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) :
    qTD b M R (m * b) (b * r + d0) N = qTD b M R (m * b) (b * r + d0) N' ↔
      qTD b M R m r N = qTD b M R m r N' ∧
        (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N ↔
          ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N') := by
  constructor
  · intro h
    have hempty := eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => [] ∈ S) h)
    have ht : ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N ↔
        ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N' := hempty
    refine ⟨?_, ht⟩
    ext v
    have hsnoc := eq_iff_iff.mp (congrArg
      (fun S : Set (List (Fin b)) => v ++ [⟨d0, hd0⟩] ∈ S) h)
    rw [mem_qTD_snoc b M R m r d0 N hb hm hr hd0,
      mem_qTD_snoc b M R m r d0 N' hb hm hr hd0] at hsnoc
    exact hsnoc
  · rintro ⟨hq, ht⟩
    ext w
    rw [qTD_step_mem b M R m r d0 N hb hm hr hd0,
      qTD_step_mem b M R m r d0 N' hb hm hr hd0]
    have ht' : (N % (m * b) = b * r + d0 ∧ occTD b (N / (m * b)) % M = R) ↔
        (N' % (m * b) = b * r + d0 ∧ occTD b (N' / (m * b)) % M = R) := by
      have hnilN := qTD_nil_mem b M R (m * b) (b * r + d0) N
      have hnilN' := qTD_nil_mem b M R (m * b) (b * r + d0) N'
      exact hnilN.symm.trans (ht.trans hnilN')
    have hqv : ∀ v, v ∈ qTD b M R m r N ↔ v ∈ qTD b M R m r N' :=
      fun v => eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => v ∈ S) hq)
    constructor
    · rintro (⟨rfl, hcond⟩ | ⟨v, rfl, hv⟩)
      · exact Or.inl ⟨rfl, ht'.1 hcond⟩
      · exact Or.inr ⟨v, rfl, (hqv v).1 hv⟩
    · rintro (⟨rfl, hcond⟩ | ⟨v, rfl, hv⟩)
      · exact Or.inl ⟨rfl, ht'.2 hcond⟩
      · exact Or.inr ⟨v, rfl, (hqv v).2 hv⟩

/-- t(N) 的数值刻画：N = r' + (m*b)·y 且 occ(y)≡R。 -/
lemma tmem_iff (b M R m r d0 N : ℕ) (hb : 2 ≤ b) (hm : 0 < m)
    (hrp : b * r + d0 < m * b) :
    ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N ↔
      ∃ y, N = (b * r + d0) + (m * b) * y ∧ occTD b y % M = R := by
  have hmpos : (0:ℕ) < m * b := by positivity
  rw [qTD_nil_mem]
  constructor
  · rintro ⟨hmod, hocc⟩
    refine ⟨N / (m * b), ?_, hocc⟩
    have hd := Nat.div_add_mod N (m * b)
    rw [hmod] at hd
    omega
  · rintro ⟨y, rfl, hocc⟩
    constructor
    · have h1 : ((b * r + d0) + (m * b) * y) % (m * b) = (b * r + d0) % (m * b) := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
      rw [h1, Nat.mod_eq_of_lt hrp]
    · have h1 : ((b * r + d0) + (m * b) * y) / (m * b) = y := by
        rw [Nat.add_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hrp, add_zero]
      rw [h1]
      exact hocc

/-- 成员的商分解：v = N/m = b*y + q0、N % m = s0（r'=b*r+d0=m*q0+s0）。 -/
lemma mem_div {b m r d0 y q0 s0 : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (hs0lt : s0 < m) (hdecomp : b * r + d0 = m * q0 + s0) :
    (((b * r + d0) + (m * b) * y) / m = b * y + q0 ∧
      ((b * r + d0) + (m * b) * y) % m = s0) := by
  have hN : (b * r + d0) + (m * b) * y = m * (b * y + q0) + s0 := by
    rw [hdecomp]; ring
  constructor
  · rw [hN, Nat.mul_add_div hm, Nat.div_eq_of_lt hs0lt, add_zero]
  · rw [hN, Nat.add_comm (m * (b * y + q0)) s0, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs0lt]

set_option maxHeartbeats 1600000 in
/-- Lemma 5：乘 b 步的增量 δ = 1 + [q0=c]。 -/
theorem sc_step (b M R m r d0 : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (LTD b M R (b * m) (b * r + d0)) = sc (LTD b M R m r) +
      (1 + (if (b * r + d0) / m = b - 1 then 1 else 0)) := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hbm : (0:ℕ) < b * m := by positivity
  have hrp : b * r + d0 < b * m := by
    have h1 : b * (r + 1) = b * r + b := by ring
    have h2 : b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 _
    have h3 : b * (r + 1) ≤ b * m := Nat.mul_le_mul_left b hr
    omega
  have hrpmb : b * r + d0 < m * b := by
    have hswap : m * b = b * m := by ring
    rwa [hswap]
  rw [sc_eq_card_qTD b M R (b * m) (b * r + d0) hb2 hbm hrp,
    sc_eq_card_qTD b M R m r hb2 hm hr]
  set B' := Set.range (qTD b M R (b * m) (b * r + d0)) with hB'def
  set B0 := Set.range (qTD b M R m r) with hB0def
  have hcoordbnd : ∀ N : ℕ, coord b M m N =
      (N % m, (xsOf b M (N / m)).1, (xsOf b M (N / m)).2.1, (xsOf b M (N / m)).2.2) ∧
        (N % m) < m ∧ (xsOf b M (N / m)).1 < 2 ∧ (xsOf b M (N / m)).2.1 < 2 ∧
          (xsOf b M (N / m)).2.2 < M := by
    intro N
    refine ⟨rfl, Nat.mod_lt _ hm, ?_, ?_, ?_⟩
    · by_cases hq0 : N / m = 0
      · simp [xsOf, hq0]
      · simp [xsOf, hq0]
    · by_cases hq0 : N / m = 0
      · simp [xsOf, hq0]
      · simp only [xsOf, if_neg hq0]
        split_ifs <;> omega
    · by_cases hq0 : N / m = 0
      · simp only [xsOf, if_pos hq0]
        omega
      · simp only [xsOf, if_neg hq0]
        exact Nat.mod_lt _ (by omega : 0 < M)
  have hfinB0 : Finite B0 := by
    let φ : B0 → Fin m × Fin 2 × Fin 2 × Fin M := fun S =>
      let c := coord b M m (Classical.choose S.2)
      (⟨c.1, (hcoordbnd (Classical.choose S.2)).2.1⟩,
        ⟨c.2.1, (hcoordbnd (Classical.choose S.2)).2.2.1⟩,
        ⟨c.2.2.1, (hcoordbnd (Classical.choose S.2)).2.2.2.1⟩,
        ⟨c.2.2.2, (hcoordbnd (Classical.choose S.2)).2.2.2.2⟩)
    apply Finite.of_injective (f := φ)
    intro S T hST
    apply Subtype.ext
    have hS := Classical.choose_spec S.2
    have hT := Classical.choose_spec T.2
    rw [← hS, ← hT]
    apply qTD_det b M R m r _ _ hb2 hm hr
    have h1 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.1.1) hST
    have h2 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.1.1) hST
    have h3 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.2.1.1) hST
    have h4 := congrArg (fun p : Fin m × Fin 2 × Fin 2 × Fin M => p.2.2.2.1) hST
    simp only [φ] at h1 h2 h3 h4
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  haveI : Finite B0 := hfinB0
  let ψ : B' → B0 × Bool := fun S =>
    (⟨qTD b M R m r (Classical.choose S.2), ⟨Classical.choose S.2, rfl⟩⟩,
      decide (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) (Classical.choose S.2)))
  have hψ : Function.Injective ψ := by
    intro S T hST
    apply Subtype.ext
    have hbase : qTD b M R m r (Classical.choose S.2) = qTD b M R m r (Classical.choose T.2) :=
      congrArg Subtype.val (congrArg Prod.fst hST)
    have ht : (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) (Classical.choose S.2)) ↔
        (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) (Classical.choose T.2)) := by
      have h2 := congrArg Prod.snd hST
      simp only [ψ] at h2
      exact decide_eq_decide.1 h2
    have hlift := (qTD_lift_iff b M R m r d0 (Classical.choose S.2) (Classical.choose T.2) hb2 hm hr hd0).2
      ⟨hbase, ht⟩
    have hswap : m * b = b * m := by ring
    rw [hswap] at hlift
    rw [← Classical.choose_spec S.2, ← Classical.choose_spec T.2]
    exact hlift
  let splitCls : Set B0 := {Q | ∃ N N', qTD b M R m r N = Q.1 ∧ qTD b M R m r N' = Q.1 ∧
      (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N) ∧
      ¬(([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N')}
  have hψrange : ∀ p : B0 × Bool, p ∈ Set.range ψ ↔
      ∃ N, qTD b M R m r N = p.1.1 ∧
        decide (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N) = p.2 := by
    intro p
    constructor
    · rintro ⟨S, hS⟩
      have hbase : qTD b M R m r (Classical.choose S.2) = p.1.1 := by
        have h1 := congrArg (fun q : B0 × Bool => q.1.1) hS
        simp only [ψ] at h1
        exact h1
      refine ⟨Classical.choose S.2, hbase, ?_⟩
      have h2 := congrArg Prod.snd hS
      simp only [ψ] at h2
      exact h2
    · rintro ⟨N, hN, hb⟩
      have hswap : (b:ℕ) * m = m * b := by ring
      have hmem : qTD b M R (m * b) (b * r + d0) N ∈ B' := by
        rw [hB'def, hswap]
        exact ⟨N, rfl⟩
      refine ⟨⟨qTD b M R (m * b) (b * r + d0) N, hmem⟩, ?_⟩
      have hchoose : qTD b M R (b * m) (b * r + d0)
          (Classical.choose hmem) = qTD b M R (m * b) (b * r + d0) N :=
        Classical.choose_spec hmem
      have hchoose2 : qTD b M R (m * b) (b * r + d0)
          (Classical.choose hmem) = qTD b M R (m * b) (b * r + d0) N := by
        have hswap : (b:ℕ) * m = m * b := by ring
        simpa only [hswap] using hchoose
      have hlift := (qTD_lift_iff b M R m r d0 (Classical.choose hmem) N hb2 hm hr hd0).1 hchoose2
      apply Prod.ext
      · apply Subtype.ext
        simp only [ψ]
        exact hlift.1.trans hN
      · simp only [ψ]
        have ht2 : ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) (Classical.choose hmem) ↔
            ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N := hlift.2
        rw [decide_eq_decide.mpr ht2]
        exact hb
  have hcard : Nat.card B' = Nat.card B0 + Nat.card splitCls := by
    classical
    let E0 : Set B0 := {Q | ∃ N, qTD b M R m r N = Q.1 ∧
      ¬(([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N)}
    let E1 : Set B0 := {Q | ∃ N, qTD b M R m r N = Q.1 ∧
      (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N)}
    have hall : ∀ Q : B0, Q ∈ E0 ∪ E1 := by
      intro Q
      obtain ⟨N, hN⟩ := Q.2
      by_cases ht : ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N
      · exact Or.inr ⟨N, hN, ht⟩
      · exact Or.inl ⟨N, hN, ht⟩
    have hsplitEq : (splitCls : Set B0) = E0 ∩ E1 := by
      ext Q
      constructor
      · rintro ⟨N, N', hN, hN', htN, htN'⟩
        exact ⟨⟨N', hN', htN'⟩, ⟨N, hN, htN⟩⟩
      · rintro ⟨⟨N', hN', htN'⟩, ⟨N, hN, htN⟩⟩
        exact ⟨N, N', hN, hN', htN, htN'⟩
    have hrangeEq : Set.range ψ =
        (fun Q : B0 => (Q, false)) '' E0 ∪ (fun Q : B0 => (Q, true)) '' E1 := by
      ext p
      rw [hψrange p]
      constructor
      · rintro ⟨N, hN, hb⟩
        have hQmem : qTD b M R m r N ∈ B0 := ⟨N, rfl⟩
        rcases hb2 : p.2 with _ | _
        · refine Or.inl ⟨⟨qTD b M R m r N, ⟨N, rfl⟩⟩, ⟨N, rfl, ?_⟩, ?_⟩
          · have hdec : decide (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N) = false := by
              rw [hb, hb2]
            exact of_decide_eq_false hdec
          · obtain ⟨b1, b2⟩ := p
            simp only [Prod.fst, Prod.snd] at hb2 hN ⊢
            subst hb2
            congr 1
            exact Subtype.ext hN
        · refine Or.inr ⟨⟨qTD b M R m r N, ⟨N, rfl⟩⟩, ⟨N, rfl, ?_⟩, ?_⟩
          · have hdec : decide (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N) = true := by
              rw [hb, hb2]
            exact of_decide_eq_true hdec
          · obtain ⟨a, b⟩ := p
            simp only [Prod.fst, Prod.snd] at hb2 hN ⊢
            subst hb2
            congr 1
            exact Subtype.ext hN
      · rintro (⟨Q, hQe, rfl⟩ | ⟨Q, hQe, rfl⟩)
        · obtain ⟨N, hN, htN⟩ := hQe
          refine ⟨N, hN, ?_⟩
          simp [decide_eq_false htN]
        · obtain ⟨N, hN, htN⟩ := hQe
          refine ⟨N, hN, ?_⟩
          simp [decide_eq_true htN]
    have hfin0 : E0.Finite := Set.Finite.subset (Set.finite_univ) (Set.subset_univ _)
    have hfin1 : E1.Finite := Set.Finite.subset (Set.finite_univ) (Set.subset_univ _)
    have hfinU : (E0 ∪ E1 : Set B0).Finite := hfin0.union hfin1
    have hfinU2 : (Set.univ : Set B0).Finite := Set.finite_univ
    have hfinU1 : ((fun Q : B0 => (Q, false)) '' E0).Finite :=
      hfin0.image _
    have hfinU2' : ((fun Q : B0 => (Q, true)) '' E1).Finite :=
      hfin1.image _
    have hfinR0 : ((fun Q : B0 => (Q, false)) '' E0 ∪
        (fun Q : B0 => (Q, true)) '' E1).Finite := hfinU1.union hfinU2'
    have hfinR : (Set.range ψ).Finite := by
      rw [hrangeEq]
      exact hfinR0
    have hcardB' : Nat.card B' = (Set.range ψ).ncard := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.ofInjective ψ hψ)
    have hU : (E0 ∪ E1 : Set B0) = Set.univ := by
      ext Q
      simp only [Set.mem_univ, iff_true]
      exact hall Q
    have hrangeCard : (hfinR.toFinset).card =
        (hfin0.toFinset).card + (hfin1.toFinset).card := by
      have hdisjf : Disjoint (hfinU1.toFinset) (hfinU2'.toFinset) := by
        rw [Finset.disjoint_left]
        intro p hp hp1
        simp only [Set.Finite.mem_toFinset, Set.mem_image] at hp hp1
        obtain ⟨Q, -, rfl⟩ := hp
        obtain ⟨Q', -, hEq⟩ := hp1
        simp at hEq
      have hRfin : hfinR.toFinset = hfinR0.toFinset := by
        rw [Set.Finite.toFinset_inj]
        exact hrangeEq
      rw [hRfin, hfinU1.toFinset_union hfinU2' hfinR0]
      rw [Finset.card_union_of_disjoint hdisjf]
      rw [hfin0.toFinset_image _ hfinU1, hfin1.toFinset_image _ hfinU2']
      rw [Finset.card_image_of_injective _ (fun a b h => by
        simpa using congrArg Prod.fst h),
        Finset.card_image_of_injective _ (fun a b h => by
        simpa using congrArg Prod.fst h)]
    have hunivC : Nat.card B0 = (hfinU.toFinset).card := by
      have h1 : (Set.univ : Set B0).ncard = Nat.card B0 := Set.ncard_univ B0
      have h2 : (Set.univ : Set B0).ncard = (E0 ∪ E1 : Set B0).ncard := by rw [hU]
      rw [← h1, h2, Set.ncard_eq_toFinset_card _ hfinU]
    have hsplitC : Nat.card splitCls =
        ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      have hfinI : (E0 ∩ E1 : Set B0).Finite := hfin0.subset Set.inter_subset_left
      have h1 : Nat.card splitCls = (E0 ∩ E1 : Set B0).ncard := by
        rw [Nat.card_coe_set_eq, hsplitEq]
      rw [h1, Set.ncard_eq_toFinset_card _ hfinI]
      congr 1
      have := hfin0.toFinset_inter hfin1 hfinI
      rw [this]
    have hB0C : (hfinU.toFinset).card = (hfin0.toFinset).card + (hfin1.toFinset).card -
        ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      have h := Finset.card_union_add_card_inter hfin0.toFinset hfin1.toFinset
      rw [← hfin0.toFinset_union hfin1 hfinU] at h
      omega
    rw [hcardB', hsplitC, hunivC]
    rw [Set.ncard_eq_toFinset_card _ hfinR] at hcardB'
    have hgoal : (Set.range ψ).ncard =
        (hfinU.toFinset).card + ((hfin0.toFinset) ∩ (hfin1.toFinset)).card := by
      rw [Set.ncard_eq_toFinset_card _ hfinR, hrangeCard, hB0C]
      have hle : ((hfin0.toFinset) ∩ (hfin1.toFinset)).card ≤
          (hfin0.toFinset).card + (hfin1.toFinset).card := by
        have hsub := Finset.card_le_card (s := hfin0.toFinset ∩ hfin1.toFinset)
          (t := hfin0.toFinset) (by intro x hx; simp at hx ⊢; exact hx.1)
        omega
      omega
    exact hgoal
  -- t(N) 刻画：N = r' + (m*b)*y，occ(y)≡R
  have ht_iff : ∀ N : ℕ,
      (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) N) ↔
        ∃ y, N = (b * r + d0) + (m * b) * y ∧ occTD b y % M = R := by
    intro N
    exact tmem_iff b M R m r d0 N hb2 hm hrpmb
  set s0 : ℕ := (b * r + d0) % m with hs0def
  set q0 : ℕ := (b * r + d0) / m with hq0def
  have hs0lt : s0 < m := Nat.mod_lt _ hm
  have hdecomp : b * r + d0 = m * q0 + s0 := (Nat.div_add_mod (b * r + d0) m).symm
  have hq0lt : q0 < b := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have hswap : b * m = m * b := by ring
    rw [hswap]
    exact hrpmb
  -- δ 分类：Nat.card splitCls = 1 + [q0=c]
  have hδ : Nat.card splitCls =
      (1 + (if (b * r + d0) / m = b - 1 then 1 else 0)) := by
    have hM0 : 0 < M := by omega
    -- 共用小引理
    have hocc_add : ∀ y : ℕ, 0 < y → occTD b (b * y + q0) =
        occTD b y + (if q0 = b - 1 ∧ y % b = b - 1 then 1 else 0) := by
      intro y hy
      have h := occTD_block b y q0 1 (by omega) hy (by rw [pow_one]; exact hq0lt) (by norm_num)
      simp only [pow_one] at h
      have ht0 : (q0 / b ^ (1 - 1)) % b = q0 := by
        rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
        exact Nat.mod_eq_of_lt hq0lt
      rw [ht0, occTD_of_lt b q0 (by omega) hq0lt, Nat.zero_add] at h
      have hform : b * y + q0 = y * b + q0 := by ring
      rw [hform, h]
    have hkmp_of_y : ∀ y : ℕ, (b * y + q0) % b = q0 := by
      intro y
      rw [Nat.add_comm (b * y) q0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0lt]
    have hxs_of_y : ∀ y : ℕ, 0 < y →
        xsOf b M (b * y + q0) =
          (1, if q0 = b - 1 then 1 else 0, occTD b (b * y + q0) % M) := by
      intro y hy
      unfold xsOf
      have hne : ¬ (b * y + q0 = 0) := by
        have hpos : 0 < b * y := Nat.mul_pos (by omega) hy
        have hpos2 : 0 < b * y + q0 := Nat.add_pos_left hpos q0
        omega
      rw [if_neg hne, hkmp_of_y]
    -- 商分解（任意 y）
    have hmem_div : ∀ y : ℕ,
        ((b * r + d0) + (m * b) * y) % m = s0 ∧
        ((b * r + d0) + (m * b) * y) / m = b * y + q0 := by
      intro y
      obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
        (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
      exact ⟨hmod, hdiv⟩
    -- t 成员 ⟹ occ(y)≡R，且 y 唯一
    have ht_y : ∀ y' : ℕ, (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0)
        ((b * r + d0) + (m * b) * y')) → occTD b y' % M = R := by
      intro y' htmem
      obtain ⟨y, hNy, hyR⟩ := (ht_iff _).1 htmem
      have h1 : ((b * r + d0) + (m * b) * y') / m = ((b * r + d0) + (m * b) * y) / m := by rw [hNy]
      obtain ⟨-, hdiv1⟩ := hmem_div y'
      obtain ⟨-, hdiv2⟩ := hmem_div y
      rw [hdiv1, hdiv2] at h1
      have hyy : y' = y := by
        have h2 : b * y' = b * y := Nat.add_right_cancel h1
        exact Nat.eq_of_mul_eq_mul_left (by omega) h2
      rwa [hyy]
    -- 见证：occ≡T、y≥1、last digit ℓ1<c
    have hex_y_lt : ∀ (T ℓ1 : ℕ), T < M → ℓ1 < b - 1 →
        ∃ y, 0 < y ∧ y % b = ℓ1 ∧ occTD b y % M = T := by
      intro T ℓ1 hT hℓ1
      obtain ⟨w, hw1, hw2, hwocc⟩ := window_occTD b M 1 T hb hM0 hT
      have hwpos : 0 < w := by omega
      have hℓ1b : ℓ1 < b := by omega
      refine ⟨b * w + ℓ1, by
        have hpos : 0 < b * w := Nat.mul_pos (by omega) hwpos
        omega, ?_, ?_⟩
      · have e : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1b]
      · have h := occTD_block b w ℓ1 1 (by omega) hwpos (by rw [pow_one]; exact hℓ1b) (by norm_num)
        simp only [pow_one] at h
        have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
          rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
          exact Nat.mod_eq_of_lt hℓ1b
        rw [ht0, occTD_of_lt b ℓ1 (by omega) hℓ1b, Nat.zero_add] at h
        have hform : b * w + ℓ1 = w * b + ℓ1 := by ring
        have hne : ¬ (ℓ1 = b - 1 ∧ w % b = b - 1) := by
          rintro ⟨h1, -⟩; omega
        rw [hform, h, if_neg hne, Nat.add_zero]
        exact hwocc
    -- 见证：occ≡T、y≥1、last digit=c
    have hex_y_c : ∀ T : ℕ, T < M →
        ∃ y, 0 < y ∧ y % b = b - 1 ∧ occTD b y % M = T := by
      intro T hT
      obtain ⟨w, hw1, hw2, hwocc⟩ := window_occTD b M 1 T hb hM0 hT
      have hwpos : 0 < w := by omega
      by_cases hwc : w % b = b - 1
      · exact ⟨w, hwpos, hwc, hwocc⟩
      · refine ⟨b * w + (b - 1), by
          have hpos : 0 < b * w := Nat.mul_pos (by omega) hwpos
          omega, ?_, ?_⟩
        · have e : (b * w + (b - 1)) % b = ((b - 1) + b * w) % b := by rw [Nat.add_comm]
          rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
        · have hc : b - 1 < b := by omega
          have h := occTD_block b w (b - 1) 1 (by omega) hwpos (by rw [pow_one]; exact hc) (by norm_num)
          simp only [pow_one] at h
          have ht0 : ((b - 1) / b ^ (1 - 1)) % b = b - 1 := by
            rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
            exact Nat.mod_eq_of_lt hc
          rw [ht0, occTD_of_lt b (b - 1) (by omega) hc, Nat.zero_add] at h
          have hform : b * w + (b - 1) = w * b + (b - 1) := by ring
          have hne : ¬ (b - 1 = b - 1 ∧ w % b = b - 1) := by
            simp only [true_and]; exact hwc
          rw [hform, h, if_neg hne, Nat.add_zero]
          exact hwocc
    -- partner t=0（ℓ1≠q0）
    have hpartner_t0 : ∀ (w ℓ1 : ℕ) (hℓ1 : ℓ1 < b) (hℓ1q : ℓ1 ≠ q0),
        ¬ (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) (s0 + m * (b * w + ℓ1))) := by
      intro w ℓ1 hℓ1 hℓ1q htmem
      obtain ⟨y, hNy, hyR⟩ := (tmem_iff b M R m r d0 (s0 + m * (b * w + ℓ1)) hb2 hm hrpmb).1 htmem
      obtain ⟨hdiv, hmod⟩ := mem_div (b := b) (m := m) (r := r) (d0 := d0) (y := y)
        (q0 := q0) (s0 := s0) hb2 hm hs0lt hdecomp
      have h1 : (s0 + m * (b * w + ℓ1)) / m = b * w + ℓ1 := by
        rw [Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]
      have hdiv' : (s0 + m * (b * w + ℓ1)) / m = b * y + q0 := by rw [hNy]; exact hdiv
      have h3 : b * w + ℓ1 = b * y + q0 := by rw [← h1, ← hdiv']
      have e1 : (b * w + ℓ1) % b = ℓ1 := by
        have e : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ1]
      have e2 : (b * y + q0) % b = q0 := hkmp_of_y y
      have h4 : ℓ1 = q0 := by rw [← e1, h3, e2]
      exact hℓ1q h4
    -- 成员类刻画
    have hmem_coord : ∀ (Q : B0), Q ∈ splitCls →
        ∃ N y, qTD b M R m r N = Q.1 ∧ N = (b * r + d0) + (m * b) * y ∧
          occTD b y % M = R ∧ N % m = s0 ∧ N / m = b * y + q0 := by
      intro Q hQ
      obtain ⟨N, N', hN, -, htN, -⟩ := hQ
      obtain ⟨y, hNy, hyR⟩ := (ht_iff N).1 htN
      obtain ⟨hmod, hdiv⟩ := hmem_div y
      exact ⟨N, y, hN, hNy, hyR, by rw [hNy]; exact hmod, by rw [hNy]; exact hdiv⟩
    -- 坐标相等 ⟹ 类相等
    have hcoord_eq : ∀ (N₁ N₂ : ℕ), N₁ % m = N₂ % m →
        xsOf b M (N₁ / m) = xsOf b M (N₂ / m) →
        qTD b M R m r N₁ = qTD b M R m r N₂ := by
      intro N₁ N₂ hm1 hxs
      apply qTD_det b M R m r N₁ N₂ hb2 hm hr
      unfold coord
      rw [hm1, hxs]
    by_cases hqc : q0 = b - 1
    · -- ===== q0=c 支：splitCls = {QA, QB}，δ=2 =====
      rw [← hq0def, if_pos hqc]
      obtain ⟨yA, hyApos, hyAmod, hyAocc⟩ := hex_y_lt R 0 hR (by omega)
      obtain ⟨yB, hyBpos, hyBmod, hyBocc⟩ := hex_y_c R hR
      obtain ⟨yA', hyA'pos, hyA'mod, hyA'occ⟩ := hex_y_c ((R + M - 1) % M) (Nat.mod_lt _ hM0)
      obtain ⟨yB', hyB'pos, hyB'mod, hyB'occ⟩ := hex_y_lt ((R + 1) % M) 0 (Nat.mod_lt _ hM0) (by omega)
      set NA := (b * r + d0) + (m * b) * yA with hNAdef
      set NB := (b * r + d0) + (m * b) * yB with hNBdef
      set NA' := (b * r + d0) + (m * b) * yA' with hNA'def
      set NB' := (b * r + d0) + (m * b) * yB' with hNB'def
      -- xs 分量（q0=c：kmp 位=1）
      have hxsA : xsOf b M (NA / m) = (1, 1, R) := by
        obtain ⟨hmod, hdiv⟩ := hmem_div yA
        rw [hdiv, hxs_of_y yA hyApos]
        have hn0 : ¬ (yA % b = b - 1) := by rw [hyAmod]; omega
        rw [if_pos hqc, hocc_add yA hyApos]
        have hne : ¬ (q0 = b - 1 ∧ yA % b = b - 1) := by simp [hn0]
        rw [if_neg hne, Nat.add_zero, hyAocc]
      have hxsB : xsOf b M (NB / m) = (1, 1, (R + 1) % M) := by
        obtain ⟨hmod, hdiv⟩ := hmem_div yB
        rw [hdiv, hxs_of_y yB hyBpos]
        rw [if_pos hqc, hocc_add yB hyBpos]
        have hpos : q0 = b - 1 ∧ yB % b = b - 1 := ⟨hqc, hyBmod⟩
        rw [if_pos hpos]
        have h1 : (occTD b yB + 1) % M = (R + 1) % M := by
          rw [Nat.add_mod, hyBocc, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
        rw [h1]
      have hxsA' : xsOf b M (NA' / m) = (1, 1, R) := by
        obtain ⟨hmod, hdiv⟩ := hmem_div yA'
        rw [hdiv, hxs_of_y yA' hyA'pos]
        rw [if_pos hqc, hocc_add yA' hyA'pos]
        have hpos : q0 = b - 1 ∧ yA' % b = b - 1 := ⟨hqc, hyA'mod⟩
        rw [if_pos hpos]
        have h1 : (occTD b yA' + 1) % M = R := by
          rw [Nat.add_mod, hyA'occ, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
          by_cases hR0 : R = 0
          · subst hR0
            rw [show ((0 + M - 1) % M + 1) % M =
              ((M - 1) + 1) % M by
              congr 2
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]]
            have : M - 1 + 1 = M := by omega
            rw [this, Nat.mod_self]
          · have h2 : (R + M - 1) % M = R - 1 := by
              rw [show R + M - 1 = (R - 1) + M by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [h2]
            have : R - 1 + 1 = R := by omega
            rw [this]; exact Nat.mod_eq_of_lt hR
        rw [h1]
      have hxsB' : xsOf b M (NB' / m) = (1, 1, (R + 1) % M) := by
        obtain ⟨hmod, hdiv⟩ := hmem_div yB'
        rw [hdiv, hxs_of_y yB' hyB'pos]
        rw [if_pos hqc, hocc_add yB' hyB'pos]
        have hn0 : ¬ (yB' % b = b - 1) := by rw [hyB'mod]; omega
        have hne : ¬ (q0 = b - 1 ∧ yB' % b = b - 1) := by simp [hn0]
        rw [if_neg hne, Nat.add_zero, hyB'occ]
      obtain ⟨hAmod, hAdiv⟩ := hmem_div yA
      obtain ⟨hBmod, hBdiv⟩ := hmem_div yB
      obtain ⟨hA'mod, hA'div⟩ := hmem_div yA'
      obtain ⟨hB'mod, hB'div⟩ := hmem_div yB'
      have hsameAA' : qTD b M R m r NA = qTD b M R m r NA' :=
        hcoord_eq NA NA' (hAmod.trans hA'mod.symm) (hxsA.trans hxsA'.symm)
      have hsameBB' : qTD b M R m r NB = qTD b M R m r NB' :=
        hcoord_eq NB NB' (hBmod.trans hB'mod.symm) (hxsB.trans hxsB'.symm)
      have htA : ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) NA :=
        (ht_iff NA).2 ⟨yA, rfl, hyAocc⟩
      have htB : ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) NB :=
        (ht_iff NB).2 ⟨yB, rfl, hyBocc⟩
      have htA' : ¬ (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) NA') := by
        intro hh
        have h1 := ht_y yA' hh
        rw [hyA'occ] at h1
        by_cases hR0 : R = 0
        · subst hR0
          rw [show (0 + M - 1) % M = M - 1 by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]] at h1
          omega
        · have h2 : (R + M - 1) % M = R - 1 := by
            rw [show R + M - 1 = (R - 1) + M by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h2] at h1
          omega
      have htB' : ¬ (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) NB') := by
        intro hh
        have h1 := ht_y yB' hh
        rw [hyB'occ] at h1
        by_cases hR1 : R + 1 < M
        · rw [Nat.mod_eq_of_lt hR1] at h1
          omega
        · have h2 : (R + 1) % M = 0 := by
            have : R + 1 = M := by omega
            rw [this, Nat.mod_self]
          rw [h2] at h1
          omega
      set QA : B0 := ⟨qTD b M R m r NA, ⟨NA, rfl⟩⟩ with hQAdef
      set QB : B0 := ⟨qTD b M R m r NB, ⟨NB, rfl⟩⟩ with hQBdef
      have hQA : QA ∈ splitCls :=
        ⟨NA, NA', rfl, hsameAA'.symm, htA, htA'⟩
      have hQB : QB ∈ splitCls :=
        ⟨NB, NB', rfl, hsameBB'.symm, htB, htB'⟩
      -- QA ≠ QB：hitting 分离（yv=M-1）
      -- QA ≠ QB：hitting 分离（yv=M-1）。δ 由核心数字决定，两侧恰一接受。
      have hne : QA ≠ QB := by
        intro hEqAB
        have hval : qTD b M R m r NA = qTD b M R m r NB := congrArg Subtype.val hEqAB
        obtain ⟨s, u, hu, hmodu, hocc, hsge⟩ :=
          hitting_coreTD b m r s0 (M - 1) hb hm hs0lt hr M hM (by omega)
        set w := wordOfLen hb2 s u with hwdef
        have hwlen : w.length = s := wordOfLen_length hb2 hu
        have hwval : val b w = u := val_wordOfLen hb2 s u
        have hmemA : w ∈ qTD b M R m r NA ↔ w ∈ qTD b M R m r NB :=
          eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => w ∈ S) hval)
        have eA := accept_of_coord b M R m r NA hb2 hm w
        have eB := accept_of_coord b M R m r NB hb2 hm w
        rw [hwlen, hwval, hAmod, hxsA] at eA
        rw [hwlen, hwval, hBmod, hxsB] at eB
        simp only [] at eA eB
        have hoccM : occTD b ((s0 * b ^ s + u) / m) ≡ M - 1 [MOD M] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
          exact hocc
        have hoccSum : ∀ c : ℕ, (c + occTD b ((s0 * b ^ s + u) / m)) % M = (c + (M - 1)) % M := by
          intro c
          exact hoccM.add_left c
        -- δ=1 支的算术事实
        have hA1 : (R + occTD b ((s0 * b ^ s + u) / m) + 1) % M = R := by
          rw [show R + occTD b ((s0 * b ^ s + u) / m) + 1 =
              (R + 1) + occTD b ((s0 * b ^ s + u) / m) by ring,
            hoccSum (R + 1)]
          have he1 : R + 1 + (M - 1) = R + M := by omega
          rw [he1, Nat.add_mod_right, Nat.mod_eq_of_lt hR]
        have hB1 : ((R + 1) % M + occTD b ((s0 * b ^ s + u) / m) + 1) % M ≠ R := by
          rw [show (R + 1) % M + occTD b ((s0 * b ^ s + u) / m) + 1 =
              ((R + 1) % M + 1) + occTD b ((s0 * b ^ s + u) / m) by ring,
            hoccSum ((R + 1) % M + 1)]
          have he2 : (R + 1) % M + 1 + (M - 1) = (R + 1) % M + M := by omega
          rw [he2, Nat.add_mod_right, Nat.mod_mod]
          by_cases hR1 : R + 1 < M
          · rw [Nat.mod_eq_of_lt hR1]; omega
          · have h6 : R + 1 = M := by omega
            rw [h6, Nat.mod_self]; omega
        have hA0 : (R + occTD b ((s0 * b ^ s + u) / m) + 0) % M ≠ R := by
          rw [show R + occTD b ((s0 * b ^ s + u) / m) + 0 =
              R + occTD b ((s0 * b ^ s + u) / m) by ring,
            hoccSum R]
          by_cases hR0 : R = 0
          · subst hR0
            show (0 + (M - 1)) % M ≠ 0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
            omega
          · have h2 : R + (M - 1) = (R - 1) + M := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : R - 1 < M)]
            omega
        have hB0 : ((R + 1) % M + occTD b ((s0 * b ^ s + u) / m) + 0) % M = R := by
          rw [show (R + 1) % M + occTD b ((s0 * b ^ s + u) / m) + 0 =
              (R + 1) % M + occTD b ((s0 * b ^ s + u) / m) by ring,
            hoccSum ((R + 1) % M)]
          by_cases hR0 : R = 0
          · subst hR0
            show ((0 + 1) % M + (M - 1)) % M = 0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
            have he : 1 + (M - 1) = M := by omega
            rw [he, Nat.mod_self]
          · by_cases hR1 : R + 1 < M
            · rw [Nat.mod_eq_of_lt hR1]
              have he : R + 1 + (M - 1) = R + M := by omega
              rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hR]
            · have h6 : R + 1 = M := by omega
              rw [h6, Nat.mod_self, Nat.zero_add,
                Nat.mod_eq_of_lt (by omega : M - 1 < M)]
              omega
        by_cases hw : w ∈ qTD b M R m r NA
        · have hPA := eA.mp hw
          have hPB := eB.mp (hmemA.mp hw)
          by_cases hdig : ((s0 * b ^ s + u) / m / b ^ (s - 1)) % b = b - 1
          · have hif : (if ((s0 * b ^ s + u) / m / b ^ (s - 1)) % b = b - 1 ∧ True then 1 else 0) = 1 :=
              if_pos ⟨hdig, trivial⟩
            rw [hmodu, hif] at hPA hPB
            exact hB1 hPB.2
          · have hif : (if ((s0 * b ^ s + u) / m / b ^ (s - 1)) % b = b - 1 ∧ True then 1 else 0) = 0 :=
              if_neg (fun hh => hdig hh.1)
            rw [hmodu, hif] at hPA hPB
            exact hA0 hPA.2
        · by_cases hdig : ((s0 * b ^ s + u) / m / b ^ (s - 1)) % b = b - 1
          · have hif : (if ((s0 * b ^ s + u) / m / b ^ (s - 1)) % b = b - 1 ∧ True then 1 else 0) = 1 :=
              if_pos ⟨hdig, trivial⟩
            rw [hmodu, hif] at eA
            exact hw (eA.mpr ⟨rfl, hA1⟩)
          · have hif : (if ((s0 * b ^ s + u) / m / b ^ (s - 1)) % b = b - 1 ∧ True then 1 else 0) = 0 :=
              if_neg (fun hh => hdig hh.1)
            rw [hmodu, hif] at eB
            exact hw (hmemA.mpr (eB.mpr ⟨rfl, hB0⟩))
      have hset : splitCls = ({QA, QB} : Set B0) := by
        ext Q
        constructor
        · intro hQ
          obtain ⟨N, y, hN, hNy, hyR, hNmod, hNdiv⟩ := hmem_coord Q hQ
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          by_cases hy0 : y = 0
          · subst hy0
            left
            apply Subtype.ext
            show Q.1 = qTD b M R m r NA
            rw [← hN]
            have hR0 : R = 0 := by
              have : occTD b 0 % M = R := hyR
              rw [occTD_zero] at this
              simp at this
              omega
            have hxN : xsOf b M (N / m) = (1, 1, R) := by
              rw [hNdiv, Nat.mul_zero, Nat.zero_add]
              unfold xsOf
              rw [if_neg (by omega : ¬ (q0 = 0))]
              rw [Nat.mod_eq_of_lt hq0lt, if_pos hqc,
                occTD_of_lt b q0 (by omega) hq0lt, hR0]
              simp
            exact hcoord_eq N NA (hNmod.trans hAmod.symm) (hxN.trans hxsA.symm)
          · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
            by_cases hyc : y % b = b - 1
            · right
              apply Subtype.ext
              show Q.1 = qTD b M R m r NB
              rw [← hN]
              have hxN : xsOf b M (N / m) = (1, 1, (R + 1) % M) := by
                rw [hNdiv, hxs_of_y y hypos]
                rw [if_pos hqc, hocc_add y hypos]
                have hpos : q0 = b - 1 ∧ y % b = b - 1 := ⟨hqc, hyc⟩
                rw [if_pos hpos]
                have h1 : (occTD b y + 1) % M = (R + 1) % M := by
                  rw [Nat.add_mod, hyR, Nat.mod_eq_of_lt (by omega : (1:ℕ) < M)]
                rw [h1]
              exact hcoord_eq N NB (hNmod.trans hBmod.symm) (hxN.trans hxsB.symm)
            · left
              apply Subtype.ext
              show Q.1 = qTD b M R m r NA
              rw [← hN]
              have hxN : xsOf b M (N / m) = (1, 1, R) := by
                rw [hNdiv, hxs_of_y y hypos]
                rw [if_pos hqc, hocc_add y hypos]
                have hne : ¬ (q0 = b - 1 ∧ y % b = b - 1) := by simp [hyc]
                rw [if_neg hne, Nat.add_zero, hyR]
              exact hcoord_eq N NA (hNmod.trans hAmod.symm) (hxN.trans hxsA.symm)
        · rintro (rfl | rfl)
          · exact hQA
          · exact hQB
      rw [hset]
      exact Set.ncard_pair hne
    · -- ===== q0<c 支：splitCls = {QM}，δ=1 =====
      rw [← hq0def, if_neg hqc]
      obtain ⟨y0, hy0pos, hy0mod, hy0occ⟩ := hex_y_lt R 0 hR (by omega)
      set NM := (b * r + d0) + (m * b) * y0 with hNMdef
      obtain ⟨hMmod, hMdiv⟩ := hmem_div y0
      have hxsM : xsOf b M (NM / m) = (1, 0, R) := by
        rw [hMdiv, hxs_of_y y0 hy0pos]
        rw [if_neg hqc, hocc_add y0 hy0pos]
        have hne : ¬ (q0 = b - 1 ∧ y0 % b = b - 1) := by simp [hqc]
        rw [if_neg hne, Nat.add_zero, hy0occ]
      have htM : ([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) NM :=
        (ht_iff NM).2 ⟨y0, rfl, hy0occ⟩
      -- partner：ℓ1 ∈ {0,1}\{q0}
      set ℓ1 : ℕ := if q0 = 1 then 0 else 1 with hℓ1def
      have hℓ1lt : ℓ1 < b - 1 := by
        simp only [hℓ1def]
        split_ifs <;> omega
      have hℓ1ne : ℓ1 ≠ q0 := by
        simp only [hℓ1def]
        split_ifs with hh <;> omega
      obtain ⟨w, hw1, hw2, hwocc⟩ := window_occTD b M 1 R hb hM0 hR
      have hwpos : 0 < w := by omega
      set NP := s0 + m * (b * w + ℓ1) with hNPdef
      have hPmod : NP % m = s0 := by
        rw [hNPdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0lt]
      have hPdiv : NP / m = b * w + ℓ1 := by
        rw [hNPdef, Nat.add_mul_div_left s0 _ hm, Nat.div_eq_of_lt hs0lt, zero_add]
      have hxsP : xsOf b M (NP / m) = (1, 0, R) := by
        rw [hPdiv]
        have hx : xsOf b M (b * w + ℓ1) =
            (1, if ℓ1 = b - 1 then 1 else 0, occTD b (b * w + ℓ1) % M) := by
          unfold xsOf
          have hne : ¬ (b * w + ℓ1 = 0) := by
            have hpos : 0 < b * w := Nat.mul_pos (by omega) hwpos
            omega
          rw [if_neg hne]
          have e : (b * w + ℓ1) % b = ℓ1 := by
            have e2 : (b * w + ℓ1) % b = (ℓ1 + b * w) % b := by rw [Nat.add_comm]
            rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : ℓ1 < b)]
          rw [e]
        rw [hx]
        have hne1 : ¬ (ℓ1 = b - 1) := by omega
        rw [if_neg hne1]
        have h := occTD_block b w ℓ1 1 (by omega) hwpos
          (by rw [pow_one]; omega) (by norm_num)
        simp only [pow_one] at h
        have ht0 : (ℓ1 / b ^ (1 - 1)) % b = ℓ1 := by
          rw [show b ^ (1 - 1 : ℕ) = 1 by norm_num, Nat.div_one]
          exact Nat.mod_eq_of_lt (by omega : ℓ1 < b)
        rw [ht0, occTD_of_lt b ℓ1 (by omega) (by omega : ℓ1 < b), Nat.zero_add] at h
        have hform : b * w + ℓ1 = w * b + ℓ1 := by ring
        have hne2 : ¬ (ℓ1 = b - 1 ∧ w % b = b - 1) := by
          rintro ⟨h1, -⟩; omega
        rw [hform, h, if_neg hne2, Nat.add_zero, hwocc]
      have hsameMP : qTD b M R m r NM = qTD b M R m r NP :=
        hcoord_eq NM NP (hMmod.trans hPmod.symm) (hxsM.trans hxsP.symm)
      have htP : ¬ (([] : List (Fin b)) ∈ qTD b M R (m * b) (b * r + d0) NP) :=
        hpartner_t0 w ℓ1 (by omega) hℓ1ne
      set QM : B0 := ⟨qTD b M R m r NM, ⟨NM, rfl⟩⟩ with hQMdef
      have hQM : QM ∈ splitCls :=
        ⟨NM, NP, rfl, hsameMP.symm, htM, htP⟩
      have hset : splitCls = ({QM} : Set B0) := by
        ext Q
        constructor
        · intro hQ
          obtain ⟨N, y, hN, hNy, hyR, hNmod, hNdiv⟩ := hmem_coord Q hQ
          simp only [Set.mem_singleton_iff]
          apply Subtype.ext
          show Q.1 = qTD b M R m r NM
          rw [← hN]
          by_cases hy0 : y = 0
          · subst hy0
            have hR0 : R = 0 := by
              have : occTD b 0 % M = R := hyR
              rw [occTD_zero] at this
              simp at this
              omega
            by_cases hq00 : q0 = 0
            · -- U 与 (1,0,0) 同类（accept_of_coord 两侧 cnt=kmp=0）
              have hxM0 : xsOf b M (NM / m) = (1, 0, R) := hxsM
              ext w'
              have e1 := accept_of_coord b M R m r N hb2 hm w'
              have e2 := accept_of_coord b M R m r NM hb2 hm w'
              have hMmod' : NM % m = s0 := hMmod
              rw [hNmod] at e1
              rw [hMmod'] at e2
              have hNdiv0 : N / m = 0 := by
                rw [hNdiv, Nat.mul_zero, Nat.zero_add, hq00]
              rw [hNdiv0, xsOf_zero] at e1
              rw [hxM0] at e2
              simp only [] at e1 e2
              subst hR0
              exact e1.trans e2.symm
            · have hxN : xsOf b M (N / m) = (1, 0, R) := by
                rw [hNdiv, Nat.mul_zero, Nat.zero_add]
                unfold xsOf
                rw [if_neg (by omega : ¬ (q0 = 0))]
                rw [Nat.mod_eq_of_lt hq0lt, if_neg hqc,
                  occTD_of_lt b q0 (by omega) hq0lt, hR0]
                simp
              exact hcoord_eq N NM (hNmod.trans hMmod.symm) (hxN.trans hxsM.symm)
          · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
            have hxN : xsOf b M (N / m) = (1, 0, R) := by
              rw [hNdiv, hxs_of_y y hypos]
              rw [if_neg hqc, hocc_add y hypos]
              have hne : ¬ (q0 = b - 1 ∧ y % b = b - 1) := by simp [hqc]
              rw [if_neg hne, Nat.add_zero, hyR]
            exact hcoord_eq N NM (hNmod.trans hMmod.symm) (hxN.trans hxsM.symm)
        · intro hQQ
          rw [hQQ]
          exact hQM
      rw [hset]
      simp [Set.ncard_singleton]

  rw [hcard, hδ]

end TD
