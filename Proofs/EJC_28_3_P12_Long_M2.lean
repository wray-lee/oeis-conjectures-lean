import Proofs.EJC_28_3_P12_General

namespace EJC28P12

/-! ### 精确商恒等式 -/

lemma shift_mod (b m q s d0 : ℕ) (hm : 0 < m) (hs : s < m) (hd0 : d0 < b) :
    (b * (m * q + s) + d0) % (m * b) = b * s + d0 := by
  have hlt : b * s + d0 < m * b := by
    nlinarith [Nat.mul_le_mul_left b (show s + 1 ≤ m by omega)]
  rw [show b * (m * q + s) + d0 = m * b * q + (b * s + d0) by ring,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma shift_div (b m q s d0 : ℕ) (hm : 0 < m) (hs : s < m) (hd0 : d0 < b) :
    (b * (m * q + s) + d0) / (m * b) = q := by
  have hlt : b * s + d0 < m * b := by
    nlinarith [Nat.mul_le_mul_left b (show s + 1 ≤ m by omega)]
  rw [show b * (m * q + s) + d0 = m * b * q + (b * s + d0) by ring,
    Nat.mul_add_div (Nat.mul_pos hm (by omega)), Nat.div_eq_of_lt hlt, add_zero]

/-- 乘底律的集合层核心：接尾数字与乘底、余数同步提升等价。 -/
lemma inT_shift (b c M R m r d0 u : ℕ)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    inT b c M R (m * b) (b * r + d0) (b * u + d0) ↔ inT b c M R m r u := by
  have hu : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  have hb : 0 < b := by omega
  constructor
  · rintro ⟨hres, hchi⟩
    have hval : b * u + d0 = b * (m * (u / m) + u % m) + d0 :=
      congrArg (fun z : ℕ => b * z + d0) hu
    rw [hval, shift_mod b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hres
    rw [hval, shift_div b m (u / m) (u % m) d0 hm (Nat.mod_lt _ hm) hd0] at hchi
    have hs : u % m = r := Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel hres)
    exact ⟨hs, hchi⟩
  · rintro ⟨hres, hchi⟩
    have hurew : u = m * (u / m) + r := by omega
    constructor
    · rw [hurew, shift_mod b m (u / m) r d0 hm hr hd0]
    · rw [hurew, shift_div b m (u / m) r d0 hm hr hd0, hchi]

/-! ### 左商族 -/

/-- 以前缀值 `N` 参数化的左商；空词对应 `N` 本身。 -/
def qT (b c M R m r N : ℕ) : Set (List (Fin b)) :=
  {w | inT b c M R m r (N * b ^ w.length + val b w)}

lemma qT_nil (b c M R m r N : ℕ) :
    ([] : List (Fin b)) ∈ qT b c M R m r N ↔ inT b c M R m r N := by
  change inT b c M R m r (N * b ^ ([] : List (Fin b)).length + val b []) ↔ _
  simp [val]

lemma mem_qT_snoc (b c M R m r d0 N : ℕ) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (v : List (Fin b)) :
    v ++ [⟨d0, hd0⟩] ∈ qT b c M R (m * b) (b * r + d0) N ↔
      v ∈ qT b c M R m r N := by
  have hr' : b * r + d0 < m * b := by
    nlinarith [Nat.mul_le_mul_left b (show r + 1 ≤ m by omega)]
  change inT b c M R (m * b) (b * r + d0)
      (N * b ^ (v ++ [(⟨d0, hd0⟩ : Fin b)]).length +
        val b (v ++ [(⟨d0, hd0⟩ : Fin b)])) ↔
    inT b c M R m r (N * b ^ v.length + val b v)
  rw [List.length_append, List.length_singleton, val_append_singleton, pow_succ]
  rw [show N * (b ^ v.length * b) + (val b v * b + (⟨d0, hd0⟩ : Fin b).val) =
      b * (N * b ^ v.length + val b v) + d0 by simp; ring]
  exact inT_shift b c M R m r d0 (N * b ^ v.length + val b v) hm hr hd0

lemma exists_append_singleton {α : Type*} (w : List α) (hw : w ≠ []) :
    ∃ v d, w = v ++ [d] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases hnil : w = []
    · subst w
      exact ⟨[], a, by simp⟩
    · obtain ⟨v, d, hvd⟩ := ih hnil
      exact ⟨a :: v, d, by simp [hvd]⟩

lemma qT_mem_cases (b c M R m r d0 N : ℕ) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (w : List (Fin b)) :
    w ∈ qT b c M R (m * b) (b * r + d0) N ↔
      (w = [] ∧ inT b c M R (m * b) (b * r + d0) N) ∨
        ∃ v, w = v ++ [⟨d0, hd0⟩] ∧ v ∈ qT b c M R m r N := by
  constructor
  · intro hw
    by_cases hnil : w = []
    · subst w
      refine Or.inl ⟨rfl, ?_⟩
      exact (qT_nil b c M R (m * b) (b * r + d0) N).1 hw
    · obtain ⟨v, d, rfl⟩ := exists_append_singleton w hnil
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
      apply Or.inr
      refine ⟨v, rfl, ?_⟩
      exact (mem_qT_snoc b c M R m r d0 N hm hr hd0 v).1 hw
  · rintro (⟨rfl, hN⟩ | ⟨v, rfl, hv⟩)
    · exact (qT_nil b c M R (m * b) (b * r + d0) N).2 hN
    · exact (mem_qT_snoc b c M R m r d0 N hm hr hd0 v).2 hv

lemma qT_lift_iff (b c M R m r d0 N N' : ℕ) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) :
    qT b c M R (m * b) (b * r + d0) N = qT b c M R (m * b) (b * r + d0) N' ↔
      qT b c M R m r N = qT b c M R m r N' ∧
        (inT b c M R (m * b) (b * r + d0) N ↔
          inT b c M R (m * b) (b * r + d0) N') := by
  constructor
  · intro h
    have hempty := eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => [] ∈ S) h)
    have ht : inT b c M R (m * b) (b * r + d0) N ↔
        inT b c M R (m * b) (b * r + d0) N' := by
      rw [← qT_nil b c M R (m * b) (b * r + d0) N,
        ← qT_nil b c M R (m * b) (b * r + d0) N']
      exact hempty
    refine ⟨?_, ht⟩
    ext v
    have hsnoc := eq_iff_iff.mp (congrArg
      (fun S : Set (List (Fin b)) => v ++ [⟨d0, hd0⟩] ∈ S) h)
    rw [mem_qT_snoc b c M R m r d0 N hm hr hd0,
      mem_qT_snoc b c M R m r d0 N' hm hr hd0] at hsnoc
    exact hsnoc
  · rintro ⟨hq, ht⟩
    ext w
    rw [qT_mem_cases b c M R m r d0 N hm hr hd0,
      qT_mem_cases b c M R m r d0 N' hm hr hd0, ht]
    have hqv : ∀ v, v ∈ qT b c M R m r N ↔ v ∈ qT b c M R m r N' :=
      fun v => eq_iff_iff.mp (congrArg (fun S : Set (List (Fin b)) => v ∈ S) hq)
    constructor
    · rintro (h | ⟨v, rfl, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, rfl, (hqv v).1 hv⟩
    · rintro (h | ⟨v, rfl, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, rfl, (hqv v).2 hv⟩

lemma qT_range_eq_fam (b c M R m r : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) :
    Set.range (qT b c M R m r) = Set.range (fam b c M R m r) := by
  ext S
  constructor
  · rintro ⟨N, rfl⟩
    refine ⟨wordOfNat hb N, ?_⟩
    ext w
    change w ∈ fam b c M R m r (wordOfNat hb N) ↔ w ∈ qT b c M R m r N
    rw [show w ∈ fam b c M R m r (wordOfNat hb N) ↔
      inT b c M R m r (val b (wordOfNat hb N) * b ^ w.length + val b w) from
        mem_append_iff b c M R m r hm hr _ _, val_wordOfNat]
    rfl
  · rintro ⟨w, rfl⟩
    refine ⟨val b w, ?_⟩
    ext v
    change v ∈ qT b c M R m r (val b w) ↔ v ∈ fam b c M R m r w
    rw [show v ∈ fam b c M R m r w ↔
      inT b c M R m r (val b w * b ^ v.length + val b v) from
        mem_append_iff b c M R m r hm hr _ _]
    rfl

lemma sc_eq_card_qT (b c M R m r : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) :
    sc (L b c M R m r) = Nat.card (Set.range (qT b c M R m r)) := by
  rw [sc_eq_card, qT_range_eq_fam b c M R m r hb hm hr]

lemma qT_finite_card (b c M R m r : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0) (hm : 0 < m)
    (hr : r < m) (hM : 2 ≤ M) :
    Finite (Set.range (qT b c M R m r)) ∧ Nat.card (Set.range (qT b c M R m r)) ≤ m * M := by
  rw [qT_range_eq_fam b c M R m r hb hm hr]
  exact fam_finite_card b c M R m r hb hc hm hr hM

/-! ### P1：成员前缀同商 -/

lemma mem_prefix_mod (b c M R m r d0 N : ℕ) (hm : 0 < m)
    (hN : inT b c M R (m * b) (b * r + d0) N) :
    N % m = (b * r + d0) % m := by
  have h := Nat.mod_mod_of_dvd N (dvd_mul_right m b)
  rw [hN.1] at h
  exact h.symm

lemma mem_prefix_div (b c M R m r d0 N : ℕ) (hm : 0 < m)
    (hN : inT b c M R (m * b) (b * r + d0) N) :
    N / m = b * (N / (m * b)) + (b * r + d0) / m := by
  have hNdecomp : N = m * b * (N / (m * b)) + (b * r + d0) := by
    have h := Nat.div_add_mod N (m * b)
    rw [hN.1] at h
    omega
  have hrdecomp : b * r + d0 = m * ((b * r + d0) / m) + (b * r + d0) % m :=
    (Nat.div_add_mod (b * r + d0) m).symm
  have heq : N = m * (b * (N / (m * b)) + (b * r + d0) / m) + (b * r + d0) % m := by
    calc N = m * b * (N / (m * b)) + (b * r + d0) := hNdecomp
      _ = _ := by
        calc m * b * (N / (m * b)) + (b * r + d0) =
            m * b * (N / (m * b)) +
              (m * ((b * r + d0) / m) + (b * r + d0) % m) := by rw [← hrdecomp]
          _ = _ := by ring
  calc N / m = (m * (b * (N / (m * b)) + (b * r + d0) / m) +
        (b * r + d0) % m) / m := congrArg (fun n : ℕ => n / m) heq
    _ = b * (N / (m * b)) + (b * r + d0) / m +
        ((b * r + d0) % m) / m := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]
    _ = b * (N / (m * b)) + (b * r + d0) / m := by
      rw [Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]

lemma mem_prefix_chi (b c M R m r d0 N : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) (hN : inT b c M R (m * b) (b * r + d0) N) :
    chi b c M (N / m) = (R + chi b c M ((b * r + d0) / m)) % M := by
  rw [mem_prefix_div b c M R m r d0 N hm hN]
  have hrp : b * r + d0 < m * b := by
    calc b * r + d0 < b * r + b := Nat.add_lt_add_left (show d0 < b from hd0) (b * r)
      _ = (r + 1) * b := by ring
      _ ≤ m * b := Nat.mul_le_mul_right b (by omega)
  have hqlt : (b * r + d0) / m < b := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    calc b * r + d0 < b * r + b := Nat.add_lt_add_left (show d0 < b from hd0) (b * r)
      _ = b * (r + 1) := by ring
      _ ≤ b * m := Nat.mul_le_mul_left b (by omega)
  by_cases hy : N / (m * b) = 0
  · have hR0 : R = 0 := by
      have hNchi := hN.2
      rw [hy, chi_zero] at hNchi
      exact hNchi.symm
    simp [hy, hR0, chi_mod]
  · have hchi := chi_add b c M (N / (m * b)) ((b * r + d0) / m) 1 hb hc (by
      simpa using hqlt)
    rw [pow_one, hN.2] at hchi
    simpa [Nat.add_comm, Nat.mul_comm] using hchi

lemma qT_eq_of_mem (b c M R m r d0 N : ℕ) (hb : 2 ≤ b) (hc : c ≠ 0)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b)
    (hN : inT b c M R (m * b) (b * r + d0) N) (N' : ℕ)
    (hN' : inT b c M R (m * b) (b * r + d0) N') :
    qT b c M R m r N = qT b c M R m r N' := by
  have hmod : val b (wordOfNat hb N) % m = val b (wordOfNat hb N') % m := by
    rw [val_wordOfNat, val_wordOfNat]
    exact (mem_prefix_mod b c M R m r d0 N hm hN).trans
      (mem_prefix_mod b c M R m r d0 N' hm hN').symm
  have hchi : chi b c M (val b (wordOfNat hb N) / m) =
      chi b c M (val b (wordOfNat hb N') / m) := by
    rw [val_wordOfNat, val_wordOfNat]
    exact (mem_prefix_chi b c M R m r d0 N hb hc hm hr hd0 hN).trans
      (mem_prefix_chi b c M R m r d0 N' hb hc hm hr hd0 hN').symm
  have hdet := quot_det b c M R m r hb hc hm hr (wordOfNat hb N) (wordOfNat hb N') hmod hchi
  ext w
  change inT b c M R m r (N * b ^ w.length + val b w) ↔
    inT b c M R m r (N' * b ^ w.length + val b w)
  simpa only [mem_append_iff b c M R m r hm hr, val_wordOfNat] using hdet w

/-! ### P2：唯一分裂类 -/

lemma exists_bad_prefix (b c M R m r d0 y Y : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c)
    (hcb : c < b) (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hr : r < m)
    (hd0 : d0 < b) (hy : chi b c M y = R)
    (hY : chi b c M Y = chi b c M ((b * r + d0) / m + b * y))
    (hYbad : Y % b ≠ (b * r + d0) / m % b) :
    ∃ N0, ¬ inT b c M R (m * b) (b * r + d0) N0 ∧
      qT b c M R m r N0 = qT b c M R m r (b * r + d0 + m * b * y) := by
  have hc : c ≠ 0 := by omega
  let s := (b * r + d0) % m
  let N0 := m * Y + s
  have hs : s < m := Nat.mod_lt _ hm
  have hN0mod : N0 % m = s := by
    dsimp [N0]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hN0div : N0 / m = Y := by
    dsimp [N0]
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hs, add_zero]
  have hNsmod : (b * r + d0 + m * b * y) % m = s := by
    dsimp [s]
    rw [show b * r + d0 + m * b * y = (b * r + d0) + m * (b * y) by ring,
      Nat.add_mul_mod_self_left]
  have hNsdiv : (b * r + d0 + m * b * y) / m = (b * r + d0) / m + b * y := by
    have hdecomp : b * r + d0 + m * b * y =
        m * ((b * r + d0) / m + b * y) + (b * r + d0) % m := by
      calc b * r + d0 + m * b * y =
          b * r + d0 + m * (b * y) := by ring
        _ = (m * ((b * r + d0) / m) + (b * r + d0) % m) + m * (b * y) := by
          rw [Nat.div_add_mod]
        _ = _ := by ring
    rw [hdecomp, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]
  have hqT : qT b c M R m r N0 = qT b c M R m r (b * r + d0 + m * b * y) := by
    have hdet := quot_det b c M R m r hb hc hm hr (wordOfNat hb N0)
      (wordOfNat hb (b * r + d0 + m * b * y))
      (by rw [val_wordOfNat, val_wordOfNat, hN0mod, hNsmod])
      (by rw [val_wordOfNat, val_wordOfNat, hN0div, hNsdiv, hY])
    ext w
    change inT b c M R m r (N0 * b ^ w.length + val b w) ↔
      inT b c M R m r ((b * r + d0 + m * b * y) * b ^ w.length + val b w)
    simpa only [mem_append_iff b c M R m r hm hr, val_wordOfNat] using hdet w
  refine ⟨N0, ?_, hqT⟩
  intro hN0
  have hmod : N0 % (m * b) = b * r + d0 := hN0.1
  have hdivdecomp : b * r + d0 = m * ((b * r + d0) / m) + s := by
    dsimp [s]
    exact (Nat.div_add_mod (b * r + d0) m).symm
  have hN0eq : N0 = m * Y + s := rfl
  rw [hN0eq, mod_mul_add m Y s b (by omega) hs, hdivdecomp] at hmod
  have hmY : m * (Y % b) = m * ((b * r + d0) / m) := Nat.add_right_cancel hmod
  have hYmod : Y % b = (b * r + d0) / m := Nat.eq_of_mul_eq_mul_left hm hmY
  have hqsmall : (b * r + d0) / m < b := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    calc b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 (b * r)
      _ = b * (r + 1) := by ring
      _ ≤ b * m := Nat.mul_le_mul_left b (by omega)
  have hYmod' : Y % b = ((b * r + d0) / m) % b := by
    rw [hYmod, Nat.mod_eq_of_lt hqsmall]
  exact hYbad hYmod'

/-! ### 从 `(qT, 是否成员)` 计数 -/

lemma sc_mul_base (b c M R m r d0 : ℕ)
    (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (L b c M R (m * b) (b * r + d0)) = sc (L b c M R m r) + 1 := by
  have hc : c ≠ 0 := by omega
  have hrp : b * r + d0 < m * b := by
    calc b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 (b * r)
      _ = (r + 1) * b := by ring
      _ ≤ m * b := Nat.mul_le_mul_right b (by omega)
  have hmul : 0 < m * b := Nat.mul_pos hm (by omega)
  classical
  let B := Set.range (qT b c M R (m * b) (b * r + d0))
  let B0 := Set.range (qT b c M R m r)
  obtain ⟨hfinB0, -⟩ := qT_finite_card b c M R m r hb hc hm hr hM
  haveI : Finite B0 := hfinB0
  have hy : chi b c M (ell b c R) = R := by
    rw [ell_chi b c M hb hc hcb hM, Nat.mod_eq_of_lt hR]
  let Ns := b * r + d0 + m * b * ell b c R
  have hNs : inT b c M R (m * b) (b * r + d0) Ns := by
    constructor
    · dsimp [Ns]
      rw [Nat.add_comm (b * r + d0), Nat.mul_add_mod, Nat.mod_eq_of_lt hrp]
    · dsimp [Ns]
      rw [Nat.add_comm (b * r + d0), Nat.mul_add_div hmul, Nat.div_eq_of_lt hrp,
        add_zero, hy]
  have hq0 : (b * r + d0) / m < b := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    calc b * r + d0 < b * r + b := Nat.add_lt_add_left hd0 (b * r)
      _ = b * (r + 1) := by ring
      _ ≤ b * m := Nat.mul_le_mul_left b (by omega)
  let τ : ℕ := if (b * r + d0) / m % b = 0 then 1 else 0
  have hτ : τ < b := by dsimp [τ]; split_ifs <;> omega
  have hτne : τ ≠ (b * r + d0) / m % b := by dsimp [τ]; split_ifs <;> omega
  obtain ⟨A, hA⟩ := chi_pad b c M 1 τ
    (chi b c M ((b * r + d0) / m + b * ell b c R))
    hb hc hcb hM (by simpa using hτ) (chi_lt b c M (by omega) _)
  let Yb := A * b + τ
  have hYchi : chi b c M Yb = chi b c M ((b * r + d0) / m + b * ell b c R) := by
    dsimp [Yb]
    simpa only [pow_one] using hA
  have hYbad : Yb % b ≠ (b * r + d0) / m % b := by
    dsimp [Yb]
    rw [show A * b + τ = τ + A * b by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hτ]
    exact hτne
  obtain ⟨Nb, hNb, hNbq⟩ := exists_bad_prefix b c M R m r d0 (ell b c R) Yb
    hb hc0 hcb hM hR hm hr hd0 hy hYchi hYbad
  have hNbq' : qT b c M R m r Nb = qT b c M R m r Ns := by simpa [Ns] using hNbq
  let P : B → Prop := fun S =>
    ∃ N, qT b c M R (m * b) (b * r + d0) N = S.1 ∧
      inT b c M R (m * b) (b * r + d0) N
  let g : B → Unit ⊕ B0 := fun S =>
    if h : P S then Sum.inl ()
    else Sum.inr ⟨qT b c M R m r (Classical.choose S.2),
      ⟨Classical.choose S.2, rfl⟩⟩
  have hg : Function.Injective g := by
    intro S T hST
    by_cases hS : P S <;> by_cases hT : P T
    · obtain ⟨N, hN, hNT⟩ := hS
      obtain ⟨N', hN', hN'T⟩ := hT
      have hb1 := qT_eq_of_mem b c M R m r d0 N hb hc hm hr hd0 hNT Ns hNs
      have hb2 := qT_eq_of_mem b c M R m r d0 N' hb hc hm hr hd0 hN'T Ns hNs
      apply Subtype.ext
      have h1 : S.1 = qT b c M R (m * b) (b * r + d0) N := hN.symm
      have h2 : T.1 = qT b c M R (m * b) (b * r + d0) N' := hN'.symm
      rw [h1, h2]
      exact (qT_lift_iff b c M R m r d0 N N' hm hr hd0).2
        ⟨hb1.trans hb2.symm, ⟨fun _ => hN'T, fun _ => hNT⟩⟩
    · exfalso
      have hSg : g S = Sum.inl () := by
        dsimp only [g]
        rw [dif_pos hS]
      have hTg : g T = Sum.inr (⟨qT b c M R m r (Classical.choose T.2),
          ⟨Classical.choose T.2, rfl⟩⟩ : B0) := by
        dsimp only [g]
        rw [dif_neg hT]
      rw [hSg, hTg] at hST
      cases hST
    · exfalso
      have hSg : g S = Sum.inr (⟨qT b c M R m r (Classical.choose S.2),
          ⟨Classical.choose S.2, rfl⟩⟩ : B0) := by
        dsimp only [g]
        rw [dif_neg hS]
      have hTg : g T = Sum.inl () := by
        dsimp only [g]
        rw [dif_pos hT]
      rw [hSg, hTg] at hST
      cases hST
    · have hnotS : ¬ inT b c M R (m * b) (b * r + d0) (Classical.choose S.2) := by
        intro hh
        exact hS ⟨Classical.choose S.2, Classical.choose_spec S.2, hh⟩
      have hnotT : ¬ inT b c M R (m * b) (b * r + d0) (Classical.choose T.2) := by
        intro hh
        exact hT ⟨Classical.choose T.2, Classical.choose_spec T.2, hh⟩
      have hSg : g S = Sum.inr (⟨qT b c M R m r (Classical.choose S.2),
          ⟨Classical.choose S.2, rfl⟩⟩ : B0) := by
        dsimp only [g]
        rw [dif_neg hS]
      have hTg : g T = Sum.inr (⟨qT b c M R m r (Classical.choose T.2),
          ⟨Classical.choose T.2, rfl⟩⟩ : B0) := by
        dsimp only [g]
        rw [dif_neg hT]
      rw [hSg, hTg] at hST
      have hbase : qT b c M R m r (Classical.choose S.2) =
          qT b c M R m r (Classical.choose T.2) :=
        congrArg Subtype.val (Sum.inr.inj hST)
      apply Subtype.ext
      calc S.1 = qT b c M R (m * b) (b * r + d0) (Classical.choose S.2) :=
            (Classical.choose_spec S.2).symm
        _ = qT b c M R (m * b) (b * r + d0) (Classical.choose T.2) :=
            (qT_lift_iff b c M R m r d0 (Classical.choose S.2) (Classical.choose T.2)
              hm hr hd0).2
              ⟨hbase, ⟨fun hh => absurd hh hnotS, fun hh => absurd hh hnotT⟩⟩
        _ = T.1 := Classical.choose_spec T.2
  have hfinB : Finite B := Finite.of_injective g hg
  haveI : Finite B := hfinB
  let nc : B0 → ℕ := fun Q =>
    if h : Q.1 = qT b c M R m r Ns then Nb else Classical.choose Q.2
  have nc_base : ∀ Q : B0, qT b c M R m r (nc Q) = Q.1 := by
    intro Q
    by_cases h : Q.1 = qT b c M R m r Ns
    · dsimp only [nc]
      rw [dif_pos h]
      exact hNbq'.trans h.symm
    · dsimp only [nc]
      rw [dif_neg h]
      exact Classical.choose_spec Q.2
  have nc_not : ∀ Q : B0, ¬ inT b c M R (m * b) (b * r + d0) (nc Q) := by
    intro Q
    by_cases h : Q.1 = qT b c M R m r Ns
    · dsimp only [nc]
      rw [dif_pos h]
      exact hNb
    · dsimp only [nc]
      rw [dif_neg h]
      intro hh
      exact h ((Classical.choose_spec Q.2).symm.trans
        (qT_eq_of_mem b c M R m r d0 (Classical.choose Q.2) hb hc hm hr hd0 hh Ns hNs))
  let f : Unit ⊕ B0 → B := fun i =>
    match i with
    | Sum.inl _ => ⟨qT b c M R (m * b) (b * r + d0) Ns, ⟨Ns, rfl⟩⟩
    | Sum.inr Q => ⟨qT b c M R (m * b) (b * r + d0) (nc Q), ⟨nc Q, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    rcases i with _ | Q <;> rcases j with _ | Q'
    · rfl
    · have heq : qT b c M R (m * b) (b * r + d0) Ns =
          qT b c M R (m * b) (b * r + d0) (nc Q') := by
        simpa only [f] using congrArg Subtype.val hij
      have ht := ((qT_lift_iff b c M R m r d0 Ns (nc Q') hm hr hd0).1 heq).2
      exact absurd (ht.mp hNs) (nc_not Q')
    · have heq : qT b c M R (m * b) (b * r + d0) (nc Q) =
          qT b c M R (m * b) (b * r + d0) Ns := by
        simpa only [f] using congrArg Subtype.val hij
      have ht := ((qT_lift_iff b c M R m r d0 (nc Q) Ns hm hr hd0).1 heq).2
      exact absurd (ht.mpr hNs) (nc_not Q)
    · have heq : qT b c M R (m * b) (b * r + d0) (nc Q) =
          qT b c M R (m * b) (b * r + d0) (nc Q') := by
        simpa only [f] using congrArg Subtype.val hij
      have hbase := ((qT_lift_iff b c M R m r d0 (nc Q) (nc Q') hm hr hd0).1 heq).1
      have hQ : Q.1 = Q'.1 := by
        rw [← nc_base Q, ← nc_base Q']
        exact hbase
      exact congrArg Sum.inr (Subtype.ext hQ)
  have hu : Nat.card B ≤ Nat.card (Unit ⊕ B0) := Nat.card_le_card_of_injective g hg
  have hl : Nat.card (Unit ⊕ B0) ≤ Nat.card B := Nat.card_le_card_of_injective f hf
  have hsum : Nat.card (Unit ⊕ B0) = Nat.card B0 + 1 := by
    rw [Nat.card_sum, Nat.card_unique]
    omega
  rw [hsum] at hu hl
  rw [sc_eq_card_qT b c M R (m * b) (b * r + d0) hb hmul hrp,
    sc_eq_card_qT b c M R m r hb hm hr]
  change Nat.card B = Nat.card B0 + 1
  omega

/-! ### 迭代 -/

lemma sc_mul_base_step (b c M R m r z : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c)
    (hcb : c < b) (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m) (hz : 0 < z)
    (hr : r < m * b ^ z) :
    sc (L b c M R (m * b ^ z) r) =
      sc (L b c M R (m * b ^ (z - 1)) (r / b)) + 1 := by
  have hbpos : 0 < b := by omega
  have hm0 : 0 < m * b ^ (z - 1) := Nat.mul_pos hm (pow_pos hbpos _)
  have hr0 : r / b < m * b ^ (z - 1) := by
    rw [Nat.div_lt_iff_lt_mul hbpos]
    have hpow : b ^ z = b ^ (z - 1) * b := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow, ← Nat.mul_assoc] at hr
    exact hr
  have h := sc_mul_base b c M R (m * b ^ (z - 1)) (r / b) (r % b)
    hb hc0 hcb hM hR hm0 hr0 (Nat.mod_lt _ hbpos)
  have hpow : b ^ z = b ^ (z - 1) * b := by
    rw [← pow_succ]; congr 1; omega
  rw [show m * b ^ (z - 1) * b = m * b ^ z by rw [hpow]; ring,
    show b * (r / b) + r % b = r from Nat.div_add_mod r b] at h
  exact h

lemma sc_mul_base_pow (b c M R m r z : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c)
    (hcb : c < b) (hM : 2 ≤ M) (hR : R < M) (hm : 0 < m)
    (hr : r < m * b ^ z) :
    sc (L b c M R (m * b ^ z) r) = sc (L b c M R m (r / b ^ z)) + z := by
  induction z generalizing r with
  | zero => simp
  | succ z ih =>
    rw [sc_mul_base_step b c M R m r (z + 1) hb hc0 hcb hM hR hm (by omega) hr]
    have hr' : r / b < m * b ^ z := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
      simpa only [pow_succ, Nat.mul_assoc] using hr
    simp only [Nat.add_sub_cancel]
    rw [ih (r / b) hr']
    have hdiv : r / b / b ^ z = r / b ^ (z + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm b]
    rw [hdiv]
    omega

/-! ### M5 的降阶 -/

lemma m5_reduce_aux (q p v c M R k r : ℕ) (hq : 2 ≤ q) (hp : 2 ≤ p)
    (hc0 : 0 < c) (hcb : c < q ^ p) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hr : r < k * q ^ v) :
    r / ((q ^ p) ^ (v / p)) < k * q ^ (v % p) ∧
      sc (L (q ^ p) c M R (k * q ^ v) r) =
        sc (L (q ^ p) c M R (k * q ^ (v % p))
          (r / ((q ^ p) ^ (v / p)))) + v / p := by
  have hb : 2 ≤ q ^ p := le_trans hq (Nat.le_self_pow (by omega) q)
  have hbpos : 0 < q ^ p := pow_pos (by omega) _
  have ht : 0 < (q ^ p) ^ (v / p) := pow_pos hbpos _
  have hv : v = p * (v / p) + v % p := by
    have h := Nat.div_add_mod v p
    omega
  have hpow : q ^ v = q ^ (v % p) * ((q ^ p) ^ (v / p)) := by
    calc q ^ v = q ^ (p * (v / p) + v % p) := congrArg (fun n : ℕ => q ^ n) hv
      _ = q ^ (p * (v / p)) * q ^ (v % p) := pow_add _ _ _
      _ = q ^ (v % p) * (q ^ p) ^ (v / p) := by rw [pow_mul]; ring
  have hm : k * q ^ v = (k * q ^ (v % p)) * ((q ^ p) ^ (v / p)) := by
    rw [hpow]
    ring
  have hr' : r < (k * q ^ (v % p)) * ((q ^ p) ^ (v / p)) := by rwa [← hm]
  have hr0 : r / ((q ^ p) ^ (v / p)) < k * q ^ (v % p) :=
    (Nat.div_lt_iff_lt_mul ht).2 hr'
  refine ⟨hr0, ?_⟩
  rw [hm]
  exact sc_mul_base_pow (q ^ p) c M R (k * q ^ (v % p)) r (v / p)
    hb hc0 hcb hM hR (Nat.mul_pos hk (pow_pos (by omega) _)) hr'

end EJC28P12
