import Proofs.Crazy205_Final
import Proofs.Crazy_Residual_Spec
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CrazyGen
open Crazy205Spec

/-!
一般奇数 k 的组装: 把 Crazy205_Final 中 205 特定的部分泛化到任意
3 ≤ k: E=[1] 旋转、基点传播 (借 Crazy205_Prop.prop_sameE_range' 与
Crazy205_Return.returnLaw_general)、残差分类组装定理。205 一致性核对
crazyKTarget_205 用 Crazy205_Bridge 的 38 个基点定理验证组装接口。
-/

/-- E=[1] 时 reduced 是模 n 减 (k-1) 的旋转 (Crazy205_Final.reduced_one_eq 的一般形式)。 -/
theorem reduced_one_eq_gen {n k d : Nat} (hn : 0 < n) (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    reduced n k [1] d = (d - 1 + n - (k - 1)) % n + 1 := by
  unfold reduced theta
  by_cases h : ([1] : List Nat).contains d
  · rw [if_pos h]
    have hmem : d ∈ ([1] : List Nat) := by simpa using h
    have hd_eq : d = 1 := List.mem_singleton.mp hmem
    subst hd_eq
    simp [omegaE]
  · rw [if_neg h]

/-- coprime 时 e 在 ZMod n 中可逆, 给出 u 使 u*e ≡ 1 (mod n)。 -/
theorem exists_mul_mod_eq_one_of_coprime_gen {n e : Nat} (hn : 1 < n)
    (hcop : Nat.Coprime n e) : ∃ u, (u * e) % n = 1 := by
  have hunit : IsUnit ((e : Nat) : ZMod n) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_comm.mp hcop
  obtain ⟨U, hU⟩ := hunit
  have hUinv : ((U⁻¹ : (ZMod n)ˣ) : ZMod n) * (U : ZMod n) = 1 := by
    have h2 : (((U⁻¹ * U : (ZMod n)ˣ)) : ZMod n) = (((1 : (ZMod n)ˣ)) : ZMod n) := by
      rw [inv_mul_cancel]
    simp only [Units.val_mul, Units.val_one] at h2
    exact h2
  refine ⟨((U⁻¹ : (ZMod n)ˣ) : ZMod n).val, ?_⟩
  haveI : NeZero n := ⟨by omega⟩
  have h1 : ((((U⁻¹ : (ZMod n)ˣ) : ZMod n).val * e : Nat) : ZMod n) = (1 : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, show ((e : Nat) : ZMod n) = (U : ZMod n) from hU.symm]
    exact hUinv
  have h2 := (ZMod.natCast_eq_natCast_iff' (((U⁻¹ : (ZMod n)ˣ) : ZMod n).val * e) 1 n).mp
    (by exact_mod_cast h1)
  have hn1 : 1 % n = 1 := Nat.mod_eq_of_lt hn
  rw [hn1] at h2
  exact h2

set_option maxRecDepth 10000 in
/-- E=[1] 的 Single: gcd(n,k-1)=1 时旋转是单圈。 -/
theorem single_one_of_coprime_gen {n k : Nat} (hkn : k ≤ n) (hn1 : 1 < n)
    (hcop : Nat.Coprime n (k - 1)) :
    Single n (reduced n k [1]) := by
  intro i hi1 hi2 j hj1 hj2
  have hn : 0 < n := by omega
  obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime_gen hn1 hcop
  set D : Nat := (i - 1 + n - (j - 1)) % n with hD
  refine ⟨u * D, ?_⟩
  haveI : NeZero n := ⟨by omega⟩
  have hgen : ∀ t, ∀ x, 1 ≤ x → x ≤ n →
      orbitIter (reduced n k [1]) t x
        = orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) t x := by
    intro t
    induction t with
    | zero => intro x _ _; rfl
    | succ t ih =>
      intro x hx1 hx2
      have hb := reduced_mem (k := k) (E := ([1] : List Nat)) hn hx1 hx2 (t := t) (i := x)
      rw [orbitIter, orbitIter, ih x hx1 hx2]
      have hstep : reduced n k [1]
            (orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) t x)
          = (fun d => (d - 1 + n - (k - 1)) % n + 1)
              (orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) t x) := by
        have hbb := rot_mem hn hx1 hx2 (t := t) (e := k - 1) (i := x)
        rw [reduced_one_eq_gen hn hbb.1 hbb.2]
      rw [hstep]
  rw [hgen _ i hi1 hi2]
  have hcast_orbit := rot_iter_cast (n := n) (e := k - 1) (t := u * D) (i := i) hn (by omega) hi1 hi2
  have hval_orbit : orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) (u * D) i - 1 < n := by
    cases hUD : u * D with
    | zero => simp only [orbitIter]; omega
    | succ s =>
      rw [orbitIter]
      have hb := rot_mem hn hi1 hi2 (t := s) (e := k - 1) (i := i)
      have hEq : (fun d => (d - 1 + n - (k - 1)) % n + 1)
            (orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) s i) - 1
          = (orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) s i - 1 + n - (k - 1)) % n := rfl
      rw [hEq]
      exact Nat.mod_lt _ hn
  have hcast_j : ((j - 1 : Nat) : ZMod n)
      = ((i - 1 : Nat) : ZMod n) - ((u * D : Nat) : ZMod n) * (((k - 1 : Nat)) : ZMod n) := by
    have hDcast : ((D : Nat) : ZMod n) = ((i - 1 : Nat) : ZMod n) - ((j - 1 : Nat) : ZMod n) := by
      have hmod : ((D : Nat) : ZMod n) = ((i - 1 + n - (j - 1) : Nat) : ZMod n) := by
        rw [hD, ZMod.natCast_mod]
      have hsub : ((i - 1 + n - (j - 1) : Nat) : ZMod n)
          = ((i - 1 : Nat) : ZMod n) - ((j - 1 : Nat) : ZMod n) := by
        have hjle : (j - 1) ≤ (i - 1) + n := by omega
        have h2 : i - 1 + n - (j - 1) = (i - 1) + n - (j - 1) := by ring_nf
        rw [h2, Nat.cast_sub hjle, Nat.cast_add, ZMod.natCast_self]
        simp
      rw [hmod, hsub]
    have hmul : ((u * D : Nat) : ZMod n) * (((k - 1 : Nat)) : ZMod n)
        = ((D : Nat) : ZMod n) := by
      rw [Nat.cast_mul]
      have hu1 : ((u * (k - 1) : Nat) : ZMod n) = (1 : ZMod n) := by
        have h2 : (u * (k - 1)) % n = 1 % n := by rw [hu, Nat.mod_eq_of_lt hn1]
        have h3 := (ZMod.natCast_eq_natCast_iff' (u * (k - 1)) 1 n).mpr h2
        simpa using h3
      have h3 : ((u : Nat) : ZMod n) * (((k - 1 : Nat)) : ZMod n) = 1 := by
        rw [← Nat.cast_mul]
        exact hu1
      calc ((u : Nat) : ZMod n) * ((D : Nat) : ZMod n) * (((k - 1 : Nat)) : ZMod n)
          = ((D : Nat) : ZMod n) * (((u : Nat) : ZMod n) * (((k - 1 : Nat)) : ZMod n)) := by ring
        _ = ((D : Nat) : ZMod n) := by rw [h3]; ring
    rw [hmul, hDcast]
    ring
  have hEq : ((orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) (u * D) i - 1 : Nat) : ZMod n)
      = ((j - 1 : Nat) : ZMod n) := by
    rw [hcast_orbit, hcast_j]
  have hval_eq : orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) (u * D) i - 1 = j - 1 := by
    have hvalL : ((((orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) (u * D) i - 1 : Nat)) : ZMod n)).val
        = orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) (u * D) i - 1 :=
      ZMod.val_natCast_of_lt hval_orbit
    have hvalR : (((j - 1 : Nat)) : ZMod n).val = j - 1 :=
      ZMod.val_natCast_of_lt (by omega)
    have h2 : ((((orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) (u * D) i - 1 : Nat)) : ZMod n)).val
        = (((j - 1 : Nat)) : ZMod n).val := by rw [hEq]
    rw [hvalL, hvalR] at h2
    exact h2
  have hge : 1 ≤ orbitIter (fun d => (d - 1 + n - (k - 1)) % n + 1) (u * D) i :=
    (rot_mem hn hi1 hi2 (t := u * D) (e := k - 1) (i := i)).1
  omega

/-- E=[1] 情形的 SolvesE (一般奇数 k)。 -/
theorem solves_one_of_coprime_gen {n k : Nat} (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    (hkn : k ≤ n) (hcop : Nat.Coprime n (k - 1)) :
    SolvesE n k [1] := by
  have hpair : ([1] : List Nat).Pairwise (· < ·) := by simp
  have hsub : ∀ e ∈ ([1] : List Nat), 1 ≤ e ∧ e ≤ n := by
    intro e he
    have he1 : e = 1 := List.mem_singleton.mp he
    subst he1
    exact ⟨by omega, by omega⟩
  have law : ReturnLaw n k [1] := returnLaw_general hk3 hkn hkodd hpair hsub
  have hsingle := single_one_of_coprime_gen hkn (by omega) hcop
  exact (reduction (by omega) law (meets_proved hkn hkodd hsub (by decide))).mpr hsingle

/-- 基例 Single 经同 E 传播得 SolvesE (一般奇数 k)。 -/
theorem solves_of_single_base_gen {n0 k m lam : Nat} (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    (hn0 : k ≤ n0) (hm : m ≤ n0) (hmpos : 0 < m)
    (hbase : Single n0 (reduced n0 k (List.range' 1 m))) :
    SolvesE (n0 + lam * (k - 1)) k (List.range' 1 m) := by
  have hprop := prop_sameE_range' (n := n0) (k := k) (m := m) (by omega) (by omega) hm hbase lam
  have hsub : ∀ e ∈ (List.range' 1 m), 1 ≤ e ∧ e ≤ n0 + lam * (k - 1) := by
    intro e he
    rw [List.mem_range'] at he
    omega
  have hne : List.range' 1 m ≠ [] := by
    intro hnil
    have hlen : (List.range' 1 m).length = m := by simp
    rw [hnil] at hlen
    simp at hlen
    omega
  have law : ReturnLaw (n0 + lam * (k - 1)) k (List.range' 1 m) :=
    returnLaw_general hk3 (by omega) hkodd range'_pairwise hsub
  exact (reduction (by omega) law (meets_proved (by omega) hkodd hsub hne)).mpr hprop

theorem coprime_add_mul_gen {n k lam : Nat} (h : Nat.Coprime n (k - 1)) :
    Nat.Coprime (n + lam * (k - 1)) (k - 1) := by
  have h2 : (n + lam * (k - 1)) % (k - 1) = n % (k - 1) := by
    rw [Nat.mul_comm lam (k - 1), Nat.add_mul_mod_self_left]
  have h3 : Nat.Coprime ((n + lam * (k - 1)) % (k - 1)) (k - 1)
      ↔ Nat.Coprime (n + lam * (k - 1)) (k - 1) :=
    ZMod.coprime_mod_iff_coprime _ _
  rw [h2] at h3
  exact h3.mp (by
    have h4 : Nat.Coprime (n % (k - 1)) (k - 1) ↔ Nat.Coprime n (k - 1) :=
      ZMod.coprime_mod_iff_coprime _ _
    exact h4.mpr h)

/-- 一般组装定理: 非互素奇残差类各有一个初段基例 Single, 则该奇数 k 的
CrazyKTarget 成立。逐 k 模块用 interval_cases 对 r 有限分拆后 discharge。 -/
theorem crazyKTarget_of_bases {k : Nat} (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    (hbase : ∀ r : Nat, r % 2 = 1 → 1 ≤ r → r ≤ k - 2 → 1 < Nat.gcd r (k - 1) →
      ∃ m, 0 < m ∧ m ≤ k - 1 + r ∧
        Single (k - 1 + r) (reduced (k - 1 + r) k (List.range' 1 m))) :
    CrazyResidualSpec.CrazyKTarget k := by
  intro n hnodd hkn
  have hd : 0 < k - 1 := by omega
  obtain ⟨lam, r, hr_lt, hdm⟩ : ∃ lam r, r < k - 1 ∧ (k - 1) * lam + r = n - (k - 1) :=
    ⟨(n - (k - 1)) / (k - 1), (n - (k - 1)) % (k - 1), Nat.mod_lt _ hd, Nat.div_add_mod _ _⟩
  have hmul : lam * (k - 1) = (k - 1) * lam := Nat.mul_comm _ _
  have hn_eq : n = (k - 1 + r) + lam * (k - 1) := by omega
  have hkeven : (k - 1) % 2 = 0 := by omega
  have hprod : (lam * (k - 1)) % 2 = 0 := by rw [Nat.mul_mod, hkeven]; simp
  have hr_odd : r % 2 = 1 := by omega
  have hr_ge : 1 ≤ r := by omega
  by_cases hcop_r : Nat.Coprime r (k - 1)
  · refine ⟨[1], ?_⟩
    rw [hn_eq]
    apply solves_one_of_coprime_gen hk3 hkodd (by omega)
    apply coprime_add_mul_gen
    have h1 : (k - 1 + r) % (k - 1) = r % (k - 1) := by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    have h2 : Nat.Coprime ((k - 1 + r) % (k - 1)) (k - 1) ↔ Nat.Coprime (k - 1 + r) (k - 1) :=
      ZMod.coprime_mod_iff_coprime _ _
    have h3 : Nat.Coprime (r % (k - 1)) (k - 1) ↔ Nat.Coprime r (k - 1) :=
      ZMod.coprime_mod_iff_coprime _ _
    rw [h1] at h2
    exact h2.mp (h3.mpr hcop_r)
  · have hgcd : 1 < Nat.gcd r (k - 1) := by
      have hne0 : Nat.gcd r (k - 1) ≠ 0 := by
        intro h0
        rw [Nat.gcd_eq_zero_iff] at h0
        omega
      have hne1 : Nat.gcd r (k - 1) ≠ 1 := hcop_r
      omega
    obtain ⟨m, hmpos, hmle, hsingle⟩ := hbase r hr_odd hr_ge (by omega) hgcd
    refine ⟨List.range' 1 m, ?_⟩
    rw [hn_eq]
    exact solves_of_single_base_gen (n0 := k - 1 + r) (m := m) (lam := lam)
      hk3 hkodd (by omega) hmle hmpos hsingle

/-- 一致性核对: 一般组装定理在 k = 205 时由 Crazy205_Bridge 的 38 个基点定理
discharge, 与已证 Crazy205Target 同路径。分支由脚本从 Bridge 源文件生成。 -/
theorem crazyKTarget_205 : CrazyResidualSpec.CrazyKTarget 205 :=
  crazyKTarget_of_bases (by decide) (by decide) fun r hrodd hr1 hrle hgcd => by
    have hrle' : r ≤ 203 := by omega
    interval_cases r <;> first
      | omega
      | exact absurd hgcd (by decide)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_207)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_213)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_219)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_221)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_225)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_231)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_237)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_243)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_249)
      | (refine ⟨55, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_255)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_261)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_267)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_273)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_279)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_285)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_289)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_291)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_297)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_303)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_309)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_315)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_321)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_323)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_327)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_333)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_339)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_345)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_351)
      | (refine ⟨55, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_357)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_363)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_369)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_375)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_381)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_387)
      | (refine ⟨19, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_391)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_393)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_399)
      | (refine ⟨5, by norm_num, by norm_num, ?_⟩; exact_mod_cast Crazy205Bridge.single_405)

#print axioms reduced_one_eq_gen
#print axioms exists_mul_mod_eq_one_of_coprime_gen
#print axioms single_one_of_coprime_gen
#print axioms solves_one_of_coprime_gen
#print axioms solves_of_single_base_gen
#print axioms coprime_add_mul_gen
#print axioms crazyKTarget_of_bases
#print axioms crazyKTarget_205

end CrazyGen
