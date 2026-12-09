import Proofs.GroupSC_T1
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# GroupSC 第一阶段：整数权推论 (0.4) 与数字计数推论

路线见 plan.md §4: sc_LG_singleton (GroupSC_T1) 加 Lw_eq_LG、
card_Hgen_phiW、mem_Hgen_phiW_iff 得整数权版；再加 L_eq_LG_ind、
Hgen_phiInd 得已发表的 sc_eq。本模块不直接引用 EJC28P12.sc_eq
或其下游；文末 rfl 只核对陈述一致。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

/-! ### 推论 (ii)：整数权版本 (0.4) -/

/-- 整数权对应的 φ : ℕ → ℤ/M，φ a = w_a mod M。 -/
def phiW (M : ℕ) (w : ℕ → ℤ) : ℕ → ZMod M := fun a => (w a : ZMod M)

/-- 加权数字和 Σ w_{d_i}（整数）。 -/
def Wsum (b : ℕ) (w : ℕ → ℤ) (n : ℕ) : ℤ := ((Nat.digits b n).map w).sum

/-- 词集 {u : val_b(u) = m n + r, Σ w_{d_i}(n) ≡ R (mod M)}。 -/
def Lw (b : ℕ) (w : ℕ → ℤ) (M : ℕ) (R : ℤ) (m r : ℕ) : Set (List (Fin b)) :=
  {u | ∃ n, Wsum b w n ≡ R [ZMOD M] ∧ val b u = m * n + r}

/-- g = gcd(M, w_1, …, w_{b-1})（w 0 = 0 时 range b 上的 gcd 与之相同）。 -/
def gW (b : ℕ) (w : ℕ → ℤ) (M : ℕ) : ℕ :=
  Nat.gcd M ((Finset.range b).gcd fun a => (w a).natAbs)

lemma cast_Wsum (b : ℕ) (w : ℕ → ℤ) (M n : ℕ) :
    ((Wsum b w n : ℤ) : ZMod M) = Phi b (phiW M w) n := by
  unfold Phi phiW Wsum
  rw [Int.cast_list_sum, List.map_map]
  rfl

/-- 接口：Lw 即 G = ℤ/M、S = {R} 的 LG。 -/
lemma Lw_eq_LG (b : ℕ) (w : ℕ → ℤ) (M : ℕ) (R : ℤ) (m r : ℕ) :
    Lw b w M R m r = LG b (phiW M w) {(R : ZMod M)} m r := by
  ext u
  simp only [Lw, LG, XG, Set.mem_setOf_eq, Set.mem_singleton_iff]
  refine exists_congr fun n => ?_
  have hcast := cast_Wsum b w M n
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [← hcast, ZMod.intCast_eq_intCast_iff]
    exact h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [← ZMod.intCast_eq_intCast_iff, hcast]
    exact h1

lemma closure_insert_zero {s : Set ℤ} :
    AddSubgroup.closure (insert (0 : ℤ) s) = AddSubgroup.closure s := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro x hx
    rcases hx with rfl | hx
    · exact (AddSubgroup.closure s).zero_mem
    · exact AddSubgroup.subset_closure hx
  · exact AddSubgroup.closure_mono (Set.subset_insert 0 s)

lemma Hgen_phiW_eq_zmultiples (b : ℕ) (w : ℕ → ℤ) (M : ℕ) (hb : 2 ≤ b) (hw0 : w 0 = 0) :
    Hgen b (phiW M w) = AddSubgroup.zmultiples (((gW b w M : ℕ) : ZMod M)) := by
  have hnatAbs : ∀ (s : Finset ℤ), (s.gcd id).natAbs = s.gcd (fun a : ℤ => a.natAbs) := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.gcd_cons, Finset.gcd_cons]
      show (GCDMonoid.gcd a (s.gcd id)).natAbs = GCDMonoid.gcd a.natAbs (s.gcd (fun a : ℤ => a.natAbs))
      rw [show (GCDMonoid.gcd a (s.gcd id)).natAbs = Nat.gcd a.natAbs (s.gcd id).natAbs from rfl, ih]
      rfl
  have hG : ((insert (M : ℤ) ((Finset.range b).image w)).gcd id) = ((gW b w M : ℕ) : ℤ) := by
    rw [Finset.gcd_insert]
    change GCDMonoid.gcd (M : ℤ) (((Finset.range b).image w).gcd id) =
      ((gW b w M : ℕ) : ℤ)
    unfold gW
    have hs := hnatAbs ((Finset.range b).image w)
    have h2 : (GCDMonoid.gcd ((M : ℤ)) (((Finset.range b).image w).gcd id)).natAbs =
        Nat.gcd M (((Finset.range b).image w).gcd (fun a : ℤ => a.natAbs)) := by
      change Nat.gcd (M : ℤ).natAbs ((((Finset.range b).image w).gcd id).natAbs) = _
      rw [hs]
      rfl
    have h3 : (0 : ℤ) ≤ GCDMonoid.gcd ((M : ℤ)) (((Finset.range b).image w).gcd id) :=
      Int.gcd_nonneg _ _
    rw [← Int.ofNat_natAbs_of_nonneg h3, h2, Finset.gcd_image] <;> rfl
  have hmap : (AddSubgroup.closure (((insert (M : ℤ) ((Finset.range b).image w)) : Finset ℤ) : Set ℤ)).map
        (Int.castAddHom (ZMod M)) = Hgen b (phiW M w) := by
    rw [AddMonoidHom.map_closure]
    unfold Hgen phiW
    congr 1
    ext y
    simp only [Set.mem_image, Finset.coe_insert, Finset.coe_image, Finset.coe_range,
      Set.mem_Iio, Int.coe_castAddHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | ⟨a, ha, rfl⟩
      · exact ⟨0, by omega, by simp [hw0]⟩
      · exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨w a, Or.inr ⟨a, ha, rfl⟩, rfl⟩
  rw [← hmap, Int.closure_eq_zmultiples_finsetGcd, hG]
  have hzm : (AddSubgroup.zmultiples (((gW b w M : ℕ) : ℤ))).map (Int.castAddHom (ZMod M)) =
      AddSubgroup.zmultiples (((gW b w M : ℕ) : ZMod M)) := by
    apply le_antisymm
    · rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.zmultiples_le, AddSubgroup.mem_comap]
      show (Int.castAddHom (ZMod M)) (((gW b w M : ℕ) : ℤ)) ∈ AddSubgroup.zmultiples (((gW b w M : ℕ) : ZMod M))
      have heq : (Int.castAddHom (ZMod M)) (((gW b w M : ℕ) : ℤ)) = (((gW b w M : ℕ) : ZMod M)) := by simp
      rw [heq]
      rw [AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, by simp⟩
    · rw [AddSubgroup.zmultiples_le]
      show (((gW b w M : ℕ) : ZMod M)) ∈ (AddSubgroup.map (Int.castAddHom (ZMod M)) (AddSubgroup.zmultiples (((gW b w M : ℕ) : ℤ))))
      rw [AddSubgroup.mem_map]
      refine ⟨((gW b w M : ℕ) : ℤ), ?_, ?_⟩
      · rw [AddSubgroup.mem_zmultiples_iff]
        exact ⟨1, by simp⟩
      · show (Int.castAddHom (ZMod M)) (((gW b w M : ℕ) : ℤ)) = (((gW b w M : ℕ) : ZMod M))
        simp
  rw [hzm]

/-- 接口：纸面稿 §0 的 |H| = M / g。 -/
lemma card_Hgen_phiW (b : ℕ) (w : ℕ → ℤ) (M : ℕ) (hb : 2 ≤ b) (hM : 0 < M) (hw0 : w 0 = 0) :
    Nat.card (Hgen b (phiW M w)) = M / gW b w M := by
  rw [Hgen_phiW_eq_zmultiples b w M hb hw0, Nat.card_zmultiples,
    ZMod.addOrderOf_coe _ (by omega : M ≠ 0)]
  have hd : gW b w M ∣ M := by unfold gW; exact Nat.gcd_dvd_left _ _
  rw [Nat.gcd_eq_right_iff_dvd.mpr hd]

/-- 接口：纸面稿 §0 的「R ∈ H 当且仅当 g ∣ R」。 -/
lemma mem_Hgen_phiW_iff (b : ℕ) (w : ℕ → ℤ) (M : ℕ) (R : ℤ) (hb : 2 ≤ b) (hM : 0 < M)
    (hw0 : w 0 = 0) :
    (R : ZMod M) ∈ Hgen b (phiW M w) ↔ (gW b w M : ℤ) ∣ R := by
  rw [Hgen_phiW_eq_zmultiples b w M hb hw0, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1b : k • (((gW b w M : ℕ) : ZMod M)) = (R : ZMod M) := hk
    rw [zsmul_eq_mul] at h1b
    have hprod : (((gW b w M : ℤ) * k : ℤ) : ZMod M) = (R : ZMod M) := by
      rw [Int.cast_mul, Int.cast_natCast, mul_comm]
      exact h1b
    rw [ZMod.intCast_eq_intCast_iff] at hprod
    have hdvd := (Int.modEq_iff_dvd).1 hprod
    obtain ⟨t, ht⟩ := hdvd
    have hgM : (gW b w M : ℤ) ∣ (M : ℤ) := by
      have hd := Nat.gcd_dvd_left M ((Finset.range b).gcd fun a => (w a).natAbs)
      exact_mod_cast hd
    have hgsub : (gW b w M : ℤ) ∣ (R - (gW b w M : ℤ) * k) := by
      rw [ht]
      simpa only [mul_comm] using Dvd.dvd.mul_left hgM t
    have hgprod : (gW b w M : ℤ) ∣ (gW b w M : ℤ) * k := dvd_mul_right _ _
    have hdvd2 : (gW b w M : ℤ) ∣ (R - (gW b w M : ℤ) * k + (gW b w M : ℤ) * k) :=
      dvd_add hgsub hgprod
    have heq : R - (gW b w M : ℤ) * k + (gW b w M : ℤ) * k = R := by ring
    rwa [heq] at hdvd2
  · intro h
    obtain ⟨k2, hk2⟩ := h
    refine ⟨k2, ?_⟩
    have hh := congrArg (fun z : ℤ => (z : ZMod M)) hk2
    simpa only [Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, mul_comm] using hh.symm

/-- 整数权 aligned formula (0.4)。M > 0 是 ZMod M 有限所需。
g = M, R = 0 时 H 平凡、U = H，值为 k + z（不是 1）。 -/
theorem sc_weighted (b : ℕ) (w : ℕ → ℤ) (M : ℕ) (R : ℤ) (k z r : ℕ)
    (hb : 2 ≤ b) (hM : 0 < M) (hw0 : w 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) :
    sc (Lw b w M R (k * b ^ z) r) =
      if (gW b w M : ℤ) ∣ R then M / gW b w M * k + z else 1 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hφ0 : phiW M w 0 = 0 := by simp [phiW, hw0]
  rw [Lw_eq_LG]
  by_cases hg : (gW b w M : ℤ) ∣ R
  · rw [if_pos hg]
    have hs := (mem_Hgen_phiW_iff b w M R hb hM hw0).2 hg
    rw [sc_LG_singleton b (phiW M w) (R : ZMod M) k z r hb hφ0 hk hkb hr hs,
      card_Hgen_phiW b w M hb hM hw0]
  · rw [if_neg hg]
    have hs := mt (mem_Hgen_phiW_iff b w M R hb hM hw0).1 hg
    refine sc_LG_empty b (phiW M w) {(R : ZMod M)} hb ?_ _ _
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    rw [Set.mem_singleton_iff] at hx1
    exact hs (hx1 ▸ hx2)

/-! ### 推论 (i)：已发表的数字计数特例 EJC28P12.sc_eq -/

/-- 数字 c 的指示权，φ a = [a = c] ∈ ℤ/M。 -/
def phiInd (M c : ℕ) : ℕ → ZMod M := fun a => if a = c then 1 else 0

lemma sum_phiInd (M c : ℕ) (l : List ℕ) :
    (l.map (phiInd M c)).sum = ((l.count c : ℕ) : ZMod M) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : a = c <;> simp [phiInd, h, add_comm]

/-- 接口：EJC28P12.L 即 G = ℤ/M、φ = phiInd M c、S = {R} 的 LG（R < M）。 -/
lemma L_eq_LG_ind (b c M R m r : ℕ) (hR : R < M) :
    L b c M R m r = LG b (phiInd M c) {(R : ZMod M)} m r := by
  ext w
  have key : ∀ n, n ∈ X b c M R ↔ n ∈ XG b (phiInd M c) {(R : ZMod M)} := by
    intro n
    simp only [X, XG, Set.mem_setOf_eq, Set.mem_singleton_iff, Phi]
    rw [sum_phiInd, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hR]
  simp only [L, LG, Set.mem_setOf_eq]
  exact exists_congr fun n => by rw [key n]

/-- 接口：c < b 时 φ c = 1 生成 ZMod M，故 H = ⊤。 -/
lemma Hgen_phiInd (b c M : ℕ) (hcb : c < b) :
    Hgen b (phiInd M c) = ⊤ := by
  have h1 : (1 : ZMod M) ∈ Hgen b (phiInd M c) :=
    AddSubgroup.subset_closure ⟨c, hcb, by simp [phiInd]⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  simpa using AddSubgroup.zsmul_mem (Hgen b (phiInd M c)) h1 n

/-- 数字计数特例。陈述与 EJC28P12.sc_eq 逐字相同（见文末 rfl 检验）。 -/
theorem sc_eq_of_group (b c M R k z r : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) :
    sc (L b c M R (k * b ^ z) r) = M * k + z := by
  haveI : NeZero M := ⟨by omega⟩
  have hφ0 : phiInd M c 0 = 0 := by unfold phiInd; rw [if_neg (by omega)]
  have hH := Hgen_phiInd b c M hcb
  have hs : (R : ZMod M) ∈ Hgen b (phiInd M c) := by rw [hH]; trivial
  rw [L_eq_LG_ind b c M R (k * b ^ z) r hR,
    sc_LG_singleton b (phiInd M c) (R : ZMod M) k z r hb hφ0 hk hkb hr hs, hH]
  simp [Nat.card_zmod]

example : @sc_eq_of_group = @EJC28P12.sc_eq := rfl

end GroupSC
