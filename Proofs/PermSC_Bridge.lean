import Proofs.PermSC_Iter
import Proofs.GroupSC_AlignedLow

/-!
# PermSC M9：交换群版是平移置换的特例

冻结稿的桥逐项搬入，并证明 `accSC_LG_one`：`LG … 1 0` 的含空词左商
与 `GroupSC.UK` 的余数类一一对应。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12
open scoped Pointwise

section Bridge

variable {G : Type*} [AddCommGroup G]

/-- `G` 的平移作为 `G` 上的置换：字母 `a` 作用为 `x ↦ φ a + x`。 -/
def transPerm (φ : ℕ → G) : ℕ → Equiv.Perm G := fun a => Equiv.addLeft (φ a)

lemma transPerm_zero {φ : ℕ → G} (hφ0 : φ 0 = 0) : transPerm φ 0 = 1 := by
  ext x
  simp [transPerm, hφ0]

/-- 平移 presenter（初态 `0`，接受集 `S`）的语言就是 `GroupSC.LG`。 -/
lemma LG_eq_LP (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ) :
    GroupSC.LG b φ S m r = LP b (transPerm φ) 0 S m r := by
  have hrun : ∀ n, run b (transPerm φ) n 0 = GroupSC.Phi b φ n := by
    intro n
    unfold run GroupSC.Phi
    generalize Nat.digits b n = l
    rw [← List.sum_reverse, ← List.map_reverse]
    generalize l.reverse = l'
    suffices h : ∀ c : G, List.foldl (fun s d => transPerm φ d s) c l' = c + (l'.map φ).sum by
      simpa using h 0
    induction l' with
    | nil => simp
    | cons d l ih =>
      intro c
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      simp only [transPerm, Equiv.coe_addLeft]
      abel
  ext w
  simp only [GroupSC.LG, GroupSC.XG, LP, XP, hrun]

/-- `LG … 1 0` 的拼接成员关系由 `Φ` 的和决定。 -/
lemma mem_append_LG_one (b : ℕ) (φ : ℕ → G) (S : Set G) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (w v : List (Fin b)) :
    w ++ v ∈ GroupSC.LG b φ S 1 0 ↔
      GroupSC.Phi b φ (val b v) + GroupSC.Phi b φ (val b w) ∈ GroupSC.Utar b φ S := by
  rw [GroupSC.mem_append_iff b φ S 1 0 Nat.one_pos Nat.zero_lt_one]
  simp only [GroupSC.inTG, Nat.div_one, Nat.mod_one, true_and]
  rw [GroupSC.Phi_add b φ hb hφ0 _ _ v.length (val_lt_base_pow_length hb v), add_comm]
  exact (GroupSC.mem_Utar_iff_of_mem_Hgen b φ S
    ((GroupSC.Hgen b φ).add_mem (GroupSC.Phi_mem_Hgen b φ _ hb)
      (GroupSC.Phi_mem_Hgen b φ _ hb))).symm

noncomputable def ukRep (b : ℕ) (φ : ℕ → G) (S : Set G) (x : GroupSC.UK b φ S) :
    ↥(GroupSC.Hgen b φ) := Classical.choose x.property

lemma ukRep_mem (b : ℕ) (φ : ℕ → G) (S : Set G) (x : GroupSC.UK b φ S) :
    (ukRep b φ S x : G) ∈ GroupSC.Utar b φ S :=
  (Classical.choose_spec x.property).1

lemma mk_ukRep (b : ℕ) (φ : ℕ → G) (S : Set G) (x : GroupSC.UK b φ S) :
    QuotientAddGroup.mk (ukRep b φ S x) = x.1 :=
  (Classical.choose_spec x.property).2

/-- 含空词的左商数 = `tCnt`（纸面稿 `acc(X_S) = t`，见 paper.tex `conj:perm` 之后一段）。
证明走 `GroupSC.UK`：含空词的左商 ↔ `H / K` 中落在 `U / K` 的陪集。 -/
lemma accSC_LG_one [Finite G] {b : ℕ} (hb : 2 ≤ b) {φ : ℕ → G} (hφ0 : φ 0 = 0) (S : Set G) :
    accSC (GroupSC.LG b φ S 1 0) = GroupSC.tCnt b φ S := by
  classical
  let C := ↥(GroupSC.Hgen b φ) ⧸
    (GroupSC.Kstab b φ S).addSubgroupOf (GroupSC.Hgen b φ)
  let f : GroupSC.UK b φ S → accSet (GroupSC.LG b φ S 1 0) := fun x =>
    ⟨{v | GroupSC.Phi b φ (val b v) + (ukRep b φ S x : G) ∈ GroupSC.Utar b φ S}, by
      let u : ↥(GroupSC.Hgen b φ) := ukRep b φ S x
      have huU : (u : G) ∈ GroupSC.Utar b φ S := ukRep_mem b φ S x
      obtain ⟨E, hE, hPhi⟩ := GroupSC.exists_Phi_eq_lt b φ hb hφ0 (u : G) u.2
      refine ⟨⟨wordOfNat hb E, ?_⟩, ?_⟩
      · ext v
        change (wordOfNat hb E ++ v ∈ GroupSC.LG b φ S 1 0) ↔ _
        rw [mem_append_LG_one b φ S hb hφ0, val_wordOfNat, hPhi]
        rfl
      · change GroupSC.Phi b φ (val b ([] : List (Fin b))) + (u : G) ∈ GroupSC.Utar b φ S
        have hval : val b ([] : List (Fin b)) = 0 := rfl
        rw [hval, GroupSC.Phi_zero, zero_add]
        exact huU⟩
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    let u : ↥(GroupSC.Hgen b φ) := ukRep b φ S x
    let v : ↥(GroupSC.Hgen b φ) := ukRep b φ S y
    have hclass : (QuotientAddGroup.mk u : C) ≠ QuotientAddGroup.mk v := by
      intro h
      apply hne
      apply Subtype.ext
      calc
        (x.1 : C) = QuotientAddGroup.mk u := (mk_ukRep b φ S x).symm
        _ = QuotientAddGroup.mk v := h
        _ = (y.1 : C) := mk_ukRep b φ S y
    obtain ⟨ℓ0, hℓ0⟩ := GroupSC.exists_suffix_sep b φ S 1 0 0 u v hb hφ0
      Nat.one_pos Nat.zero_lt_one hclass
    obtain ⟨e, he, hmod, hu, hv⟩ := hℓ0 ℓ0 le_rfl
    have hu' : (u : G) + GroupSC.Phi b φ e ∈ GroupSC.Utar b φ S := by
      simpa only [zero_mul, zero_add, Nat.div_one] using hu
    have hv' : (v : G) + GroupSC.Phi b φ e ∉ GroupSC.Utar b φ S := by
      simpa only [zero_mul, zero_add, Nat.div_one] using hv
    let p := wordOfLen hb ℓ0 e
    have hx : p ∈ {z | GroupSC.Phi b φ (val b z) + (u : G) ∈ GroupSC.Utar b φ S} := by
      change GroupSC.Phi b φ (val b p) + (u : G) ∈ GroupSC.Utar b φ S
      rw [show val b p = e from val_wordOfLen hb ℓ0 e, add_comm]
      exact hu'
    have hsets := congrArg Subtype.val hxy
    have hy : p ∈ (f y : Set (List (Fin b))) := by
      rw [← hsets]
      exact hx
    have hy' : GroupSC.Phi b φ (val b p) + (v : G) ∈ GroupSC.Utar b φ S := by
      change p ∈ {z | GroupSC.Phi b φ (val b z) + (ukRep b φ S y : G) ∈ GroupSC.Utar b φ S} at hy
      exact hy
    exact hv' (by
      rw [show val b p = e from val_wordOfLen hb ℓ0 e] at hy'
      simpa only [add_comm] using hy')
  -- 每个含空词左商都来自一个成员词的 Φ 类。
  have hsurj : Function.Surjective f := by
    intro T
    obtain ⟨w, hw, hT⟩ := (mem_accSet_iff _ T.1).1 T.2
    have hwPhi : GroupSC.Phi b φ (val b w) ∈ GroupSC.Utar b φ S :=
      (GroupSC.mem_Utar_iff_of_mem_Hgen b φ S
        (GroupSC.Phi_mem_Hgen b φ (val b w) hb)).2 (by
          simpa only [Nat.div_one] using
            ((GroupSC.mem_LG_state b φ S 1 0 Nat.one_pos Nat.zero_lt_one w).1 hw).2)
    let x : GroupSC.UK b φ S :=
      ⟨QuotientAddGroup.mk (GroupSC.PhiH b φ hb (val b w)),
        ⟨GroupSC.PhiH b φ hb (val b w), hwPhi, rfl⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    rw [hT]
    ext v
    change (v ∈ {v | GroupSC.Phi b φ (val b v) +
      (ukRep b φ S x : G) ∈ GroupSC.Utar b φ S}) ↔ _
    change (GroupSC.Phi b φ (val b v) + (ukRep b φ S x : G) ∈ GroupSC.Utar b φ S) ↔
      (w ++ v ∈ GroupSC.LG b φ S 1 0)
    rw [mem_append_LG_one b φ S hb hφ0]
    have h := mk_ukRep b φ S x
    change QuotientAddGroup.mk (ukRep b φ S x) =
      QuotientAddGroup.mk (GroupSC.PhiH b φ hb (val b w)) at h
    have hK := QuotientAddGroup.eq.mp h
    have hK' : (ukRep b φ S x : G) - GroupSC.Phi b φ (val b w) ∈ GroupSC.Kstab b φ S := by
      rw [sub_eq_add_neg]
      rw [AddSubgroup.mem_addSubgroupOf] at hK
      have hneg := (GroupSC.Kstab b φ S).neg_mem hK
      convert hneg using 1 <;> simp only [AddSubgroup.coe_neg, AddSubgroup.coe_add] <;> abel
    have hc := (GroupSC.mem_U_congr b φ S hK' (x := GroupSC.Phi b φ (val b v))).symm
    rw [add_comm (ukRep b φ S x : G) (GroupSC.Phi b φ (val b v)),
      add_comm (GroupSC.Phi b φ (val b w)) (GroupSC.Phi b φ (val b v))] at hc
    exact hc.symm
  unfold accSC
  rw [← GroupSC.card_UK_eq_tCnt]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf, hsurj⟩)).symm

/-- `sc (LG … 1 0) = cIdx`：旧定理 `GroupSC.sc_LG_aligned` 在 `k = 1, z = 0, r = 0` 的特例。 -/
lemma sc_LG_one [Finite G] {b : ℕ} (hb : 2 ≤ b) {φ : ℕ → G} (hφ0 : φ 0 = 0) (S : Set G)
    (hU : (GroupSC.Utar b φ S).Nonempty) :
    sc (GroupSC.LG b φ S 1 0) = GroupSC.cIdx b φ S := by
  have h := GroupSC.sc_LG_aligned b φ S 1 0 0 hb hφ0 Nat.one_pos
    (Nat.coprime_one_left b) (by simp) hU
  simpa using h

lemma tCnt_pos [Finite G] {b : ℕ} (φ : ℕ → G) (S : Set G)
    (hU : (GroupSC.Utar b φ S).Nonempty) : 0 < GroupSC.tCnt b φ S := by
  rw [← GroupSC.card_UK_eq_tCnt]
  obtain ⟨u, hu⟩ := hU
  exact Nat.card_pos_iff.2 ⟨⟨_, (GroupSC.mk_mem_UK_iff b φ S
    ⟨u, GroupSC.Utar_subset_Hgen b φ S hu⟩).2 hu⟩, inferInstance⟩

/-- 一致性推论：`GroupSC.sc_LG_aligned` 可由 `sc_LP_aligned` 推出
（陈述与 `GroupSC.sc_LG_aligned` 逐字相同，文末 `rfl` 核对）。 -/
theorem sc_LG_aligned_via_perm [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (hU : (GroupSC.Utar b φ S).Nonempty) :
    sc (GroupSC.LG b φ S (k * b ^ z) r) =
      k * GroupSC.cIdx b φ S + z * GroupSC.tCnt b φ S := by
  have hacc : accP b (transPerm φ) 0 S = GroupSC.tCnt b φ S := by
    unfold accP
    rw [← LG_eq_LP]
    exact accSC_LG_one hb hφ0 S
  have h := sc_LP_aligned b (transPerm φ) 0 S k z r hb (transPerm_zero hφ0) hk hkb hr
    (by rw [hacc]; exact tCnt_pos φ S hU)
  rw [← LG_eq_LP, ← LG_eq_LP, hacc, sc_LG_one hb hφ0 S hU] at h
  exact h

example : @sc_LG_aligned_via_perm = @GroupSC.sc_LG_aligned := rfl

end Bridge

end PermSC
