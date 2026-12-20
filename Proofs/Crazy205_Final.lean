import Proofs.Crazy205_Spec
import Proofs.Crazy205_Reduce
import Proofs.Crazy205_Return
import Proofs.Crazy205_Meets
import Proofs.Crazy205_Prop
import Proofs.Crazy205_Bridge
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace Crazy205Spec

/-!
k=205 最终组装: E=[1] 类的直接 rotation 证明、奇数 mod 204
分类表、基例 Single 经 same-E 传播与 reduction 得 Crazy205Target。
基例 Single 由 Crazy205_Bridge 的 single_207 等 38 个基点定理桥接给出。
E=[1] 的 Lean 结论只有充分性: gcd(n,204)=1 时 Single 成立
(single_one_of_coprime)。反向蕴含未形式化。
-/

/-- E=[1] 时 reduced 是模 n 减 204 的旋转: omegaE 把 1 映回 1。 -/
theorem reduced_one_eq {n d : Nat} (hn : 0 < n) (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    reduced n 205 [1] d = (d - 1 + n - 204) % n + 1 := by
  unfold reduced theta
  by_cases h : ([1] : List Nat).contains d
  · rw [if_pos h]
    have hmem : d ∈ ([1] : List Nat) := by simpa using h
    have hd_eq : d = 1 := List.mem_singleton.mp hmem
    subst hd_eq
    simp [omegaE]
  · rw [if_neg h]

/-- ZMod 坐标里旋转一步。 -/
theorem rot_step_cast {n e d : Nat} (hn : 0 < n) (he : e ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    (((d - 1 + n - e) % n : Nat) : ZMod n) = ((d - 1 : Nat) : ZMod n) - ((e : Nat) : ZMod n) := by
  haveI : NeZero n := ⟨by omega⟩
  have h1 : (((d - 1 + n - e) % n : Nat) : ZMod n) = ((d - 1 + n - e : Nat) : ZMod n) :=
    ZMod.natCast_mod _ _
  rw [h1]
  have hle : e ≤ d - 1 + n := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ d), ZMod.natCast_self]
  simp

/-- 旋转轨道留在 [1,n] 内。 -/
theorem rot_mem {n e t i : Nat} (hn : 0 < n) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    1 ≤ orbitIter (fun d => (d - 1 + n - e) % n + 1) t i ∧
      orbitIter (fun d => (d - 1 + n - e) % n + 1) t i ≤ n := by
  induction t generalizing i with
  | zero => exact ⟨hi1, hi2⟩
  | succ t ih =>
    rw [orbitIter]
    exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt _ hn)⟩

/-- reduced 轨道留在 [1,n] 内。 -/
theorem reduced_mem {n k : Nat} {E : List Nat} (hn : 0 < n) {t i : Nat}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    1 ≤ orbitIter (reduced n k E) t i ∧ orbitIter (reduced n k E) t i ≤ n := by
  induction t generalizing i with
  | zero => exact ⟨hi1, hi2⟩
  | succ t ih =>
    rw [orbitIter]
    exact reduced_bound hn

set_option maxRecDepth 10000 in
/-- 旋转迭代的 ZMod 坐标: 第 t 步坐标等于 (i-1) - t*e。 -/
theorem rot_iter_cast {n e t i : Nat} (hn : 0 < n) (he : e ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    ((orbitIter (fun d => (d - 1 + n - e) % n + 1) t i - 1 : Nat) : ZMod n)
      = ((i - 1 : Nat) : ZMod n) - ((t : Nat) : ZMod n) * ((e : Nat) : ZMod n) := by
  induction t generalizing i with
  | zero =>
    simp only [orbitIter, Nat.cast_zero, zero_mul, sub_zero]
  | succ t ih =>
    have hb := rot_mem hn hi1 hi2 (t := t) (e := e) (i := i)
    have hih : ((orbitIter (fun d => (d - 1 + n - e) % n + 1) t i - 1 : Nat) : ZMod n)
        = ((i - 1 : Nat) : ZMod n) - ((t : Nat) : ZMod n) * ((e : Nat) : ZMod n) := ih hi1 hi2
    have hcast : ((orbitIter (fun d => (d - 1 + n - e) % n + 1) (t + 1) i - 1 : Nat) : ZMod n)
        = (((orbitIter (fun d => (d - 1 + n - e) % n + 1) t i - 1 + n - e) % n : Nat) : ZMod n) := by
      rw [orbitIter]
      have hEq : (fun d => (d - 1 + n - e) % n + 1)
            (orbitIter (fun d => (d - 1 + n - e) % n + 1) t i) - 1
          = (orbitIter (fun d => (d - 1 + n - e) % n + 1) t i - 1 + n - e) % n := rfl
      rw [hEq]
    rw [hcast, rot_step_cast hn he hb.1 hb.2, hih]
    push_cast
    have hsucc : ((t + 1 : Nat) : ZMod n) * ((e : Nat) : ZMod n)
        = ((t : Nat) : ZMod n) * ((e : Nat) : ZMod n) + ((e : Nat) : ZMod n) := by
      rw [Nat.cast_succ]
      ring
    push_cast
    ring

/-- coprime 时 204 在 ZMod n 中可逆, 给出 u 使 u*204 ≡ 1 (mod n)。 -/
theorem exists_mul_mod_eq_one_of_coprime {n : Nat} (hn : 1 < n)
    (hcop : Nat.Coprime n 204) : ∃ u, (u * 204) % n = 1 := by
  have hunit : IsUnit ((204 : Nat) : ZMod n) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_comm.mp hcop
  obtain ⟨U, hU⟩ := hunit
  have hUinv : ((U⁻¹ : (ZMod n)ˣ) : ZMod n) * (U : ZMod n) = 1 := by
    have h2 : (((U⁻¹ * U : (ZMod n)ˣ)) : ZMod n) = (((1 : (ZMod n)ˣ)) : ZMod n) := by
      rw [inv_mul_cancel]
    simp only [Units.val_mul, Units.val_one] at h2
    exact h2
  refine ⟨((U⁻¹ : (ZMod n)ˣ) : ZMod n).val, ?_⟩
  have hI : NeZero n := ⟨by omega⟩
  have h1 : ((((U⁻¹ : (ZMod n)ˣ) : ZMod n).val * 204 : Nat) : ZMod n) = (1 : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, show ((204 : Nat) : ZMod n) = (U : ZMod n) from hU.symm]
    exact hUinv
  have h2 := (ZMod.natCast_eq_natCast_iff' (((U⁻¹ : (ZMod n)ˣ) : ZMod n).val * 204) 1 n).mp
    (by exact_mod_cast h1)
  have hn1 : 1 % n = 1 := Nat.mod_eq_of_lt hn
  rw [hn1] at h2
  exact h2

set_option maxRecDepth 10000 in
/-- E=[1] 的 Single: gcd(n,204)=1 时旋转是单圈。 -/
theorem single_one_of_coprime {n : Nat} (h204 : 204 ≤ n)
    (hcop : Nat.Coprime n 204) :
    Single n (reduced n 205 [1]) := by
  intro i hi1 hi2 j hj1 hj2
  have hn : 0 < n := by omega
  have hn1 : 1 < n := by omega
  obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime hn1 hcop
  set D : Nat := (i - 1 + n - (j - 1)) % n with hD
  refine ⟨u * D, ?_⟩
  haveI : NeZero n := ⟨by omega⟩
  have hgen : ∀ t, ∀ x, 1 ≤ x → x ≤ n →
      orbitIter (reduced n 205 [1]) t x
        = orbitIter (fun d => (d - 1 + n - 204) % n + 1) t x := by
    intro t
    induction t with
    | zero => intro x _ _; rfl
    | succ t ih =>
      intro x hx1 hx2
      have hb := reduced_mem (k := 205) (E := ([1] : List Nat)) hn hx1 hx2 (t := t) (i := x)
      rw [orbitIter, orbitIter, ih x hx1 hx2]
      have hstep : reduced n 205 [1]
            (orbitIter (fun d => (d - 1 + n - 204) % n + 1) t x)
          = (fun d => (d - 1 + n - 204) % n + 1)
              (orbitIter (fun d => (d - 1 + n - 204) % n + 1) t x) := by
        have hbb := rot_mem hn hx1 hx2 (t := t) (e := 204) (i := x)
        rw [reduced_one_eq hn hbb.1 hbb.2]
      rw [hstep]
  rw [hgen _ i hi1 hi2]
  have hcast_orbit := rot_iter_cast (n := n) (e := 204) (t := u * D) (i := i) hn (by omega) hi1 hi2
  have hval_orbit : orbitIter (fun d => (d - 1 + n - 204) % n + 1) (u * D) i - 1 < n := by
    cases hUD : u * D with
    | zero => simp only [orbitIter]; omega
    | succ s =>
      rw [orbitIter]
      have hb := rot_mem hn hi1 hi2 (t := s) (e := 204) (i := i)
      have hEq : (fun d => (d - 1 + n - 204) % n + 1)
            (orbitIter (fun d => (d - 1 + n - 204) % n + 1) s i) - 1
          = (orbitIter (fun d => (d - 1 + n - 204) % n + 1) s i - 1 + n - 204) % n := rfl
      rw [hEq]
      exact Nat.mod_lt _ hn
  have hcast_j : ((j - 1 : Nat) : ZMod n)
      = ((i - 1 : Nat) : ZMod n) - ((u * D : Nat) : ZMod n) * ((204 : Nat) : ZMod n) := by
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
    have hmul : ((u * D : Nat) : ZMod n) * ((204 : Nat) : ZMod n)
        = ((D : Nat) : ZMod n) := by
      rw [Nat.cast_mul]
      have hu204 : ((u * 204 : Nat) : ZMod n) = (1 : ZMod n) := by
        have h2 : (u * 204) % n = 1 % n := by rw [hu, Nat.mod_eq_of_lt hn1]
        have h3 := (ZMod.natCast_eq_natCast_iff' (u * 204) 1 n).mpr h2
        simpa using h3
      have h3 : ((u : Nat) : ZMod n) * ((204 : Nat) : ZMod n) = 1 := by
        rw [← Nat.cast_mul]
        exact hu204
      calc ((u : Nat) : ZMod n) * ((D : Nat) : ZMod n) * ((204 : Nat) : ZMod n)
          = ((D : Nat) : ZMod n) * (((u : Nat) : ZMod n) * ((204 : Nat) : ZMod n)) := by ring
        _ = ((D : Nat) : ZMod n) := by rw [h3]; ring
    rw [hmul, hDcast]
    ring
  have hEq : ((orbitIter (fun d => (d - 1 + n - 204) % n + 1) (u * D) i - 1 : Nat) : ZMod n)
      = ((j - 1 : Nat) : ZMod n) := by
    rw [hcast_orbit, hcast_j]
  have hval_eq : orbitIter (fun d => (d - 1 + n - 204) % n + 1) (u * D) i - 1 = j - 1 := by
    have hvalL : ((((orbitIter (fun d => (d - 1 + n - 204) % n + 1) (u * D) i - 1 : Nat)) : ZMod n)).val
        = orbitIter (fun d => (d - 1 + n - 204) % n + 1) (u * D) i - 1 :=
      ZMod.val_natCast_of_lt hval_orbit
    have hvalR : (((j - 1 : Nat)) : ZMod n).val = j - 1 :=
      ZMod.val_natCast_of_lt (by omega)
    have h2 : ((((orbitIter (fun d => (d - 1 + n - 204) % n + 1) (u * D) i - 1 : Nat)) : ZMod n)).val
        = (((j - 1 : Nat)) : ZMod n).val := by rw [hEq]
    rw [hvalL, hvalR] at h2
    exact h2
  have hge : 1 ≤ orbitIter (fun d => (d - 1 + n - 204) % n + 1) (u * D) i :=
    (rot_mem hn hi1 hi2 (t := u * D) (e := 204) (i := i)).1
  omega

/-- E=[1] 情形的 SolvesE。 -/
theorem solves_one_of_coprime {n : Nat} (h204 : 205 ≤ n)
    (hcop : Nat.Coprime n 204) :
    SolvesE n 205 [1] := by
  have hpair : ([1] : List Nat).Pairwise (· < ·) := by simp
  have hsub : ∀ e ∈ ([1] : List Nat), 1 ≤ e ∧ e ≤ n := by
    intro e he
    have he1 : e = 1 := List.mem_singleton.mp he
    subst he1
    exact ⟨by omega, by omega⟩
  have law : ReturnLaw n 205 [1] :=
    returnLaw_general (by decide) h204 (by decide) hpair hsub
  have hsingle := single_one_of_coprime (by omega) hcop
  exact (reduction (by decide) law (meets_205 h204 hsub (by decide))).mpr hsingle

/-- 基例 Single 经同 E 传播得 SolvesE。 -/
theorem solves_of_single_base {n0 m lam : Nat} (hn0 : 205 ≤ n0) (hm : m ≤ n0) (hmpos : 0 < m)
    (hbase : Single n0 (reduced n0 205 (List.range' 1 m))) :
    SolvesE (n0 + lam * 204) 205 (List.range' 1 m) := by
  have hprop := prop_sameE_205 (n := n0) (m := m) (by omega) hn0 hm hbase lam
  have hsub : ∀ e ∈ (List.range' 1 m), 1 ≤ e ∧ e ≤ n0 + lam * 204 := by
    intro e he
    rw [List.mem_range'] at he
    omega
  have hne : List.range' 1 m ≠ [] := by
    intro hnil
    have hlen : (List.range' 1 m).length = m := by simp
    rw [hnil] at hlen
    simp at hlen
    omega
  have law : ReturnLaw (n0 + lam * 204) 205 (List.range' 1 m) := by
    apply returnLaw_205_initial (n := n0 + lam * 204) (m := m)
    · omega
    · have hmlt := hm; omega
  exact (reduction (by decide) law (meets_205 (by omega) hsub hne)).mpr hprop

theorem coprime_add_mul {n lam : Nat} (h : Nat.Coprime n 204) :
    Nat.Coprime (n + lam * 204) 204 := by
  have h2 : (n + lam * 204) % 204 = n % 204 := by
    rw [Nat.mul_comm lam 204, Nat.add_mul_mod_self_left]
  have h3 : Nat.Coprime ((n + lam * 204) % 204) 204 ↔ Nat.Coprime (n + lam * 204) 204 :=
    ZMod.coprime_mod_iff_coprime _ _
  rw [h2] at h3
  exact h3.mp (by
    have h4 : Nat.Coprime (n % 204) 204 ↔ Nat.Coprime n 204 := ZMod.coprime_mod_iff_coprime _ _
    exact h4.mpr h)

theorem odd_residue_classify (r : Nat) (hr_odd : r % 2 = 1) (hr_le : r ≤ 203) :
    Nat.Coprime (204 + r) 204 ∨ r = 3 ∨ r = 9 ∨ r = 15 ∨ r = 17 ∨ r = 21 ∨ r = 27
      ∨ r = 33 ∨ r = 39 ∨ r = 45 ∨ r = 51 ∨ r = 57 ∨ r = 63 ∨ r = 69 ∨ r = 75
      ∨ r = 81 ∨ r = 85 ∨ r = 87 ∨ r = 93 ∨ r = 99 ∨ r = 105 ∨ r = 111 ∨ r = 117
      ∨ r = 119 ∨ r = 123 ∨ r = 129 ∨ r = 135 ∨ r = 141 ∨ r = 147 ∨ r = 153
      ∨ r = 159 ∨ r = 165 ∨ r = 171 ∨ r = 177 ∨ r = 183 ∨ r = 187 ∨ r = 189
      ∨ r = 195 ∨ r = 201 := by
  have hr1 : 1 ≤ r := by omega
  interval_cases r <;> first | omega | decide


open Crazy205Bridge in
theorem crazy205Target : Crazy205Target := by
  intro n hnodd hn205
  obtain ⟨lam, r, hr_eq, hr_lt⟩ : ∃ lam r, n = 204 + r + lam * 204 ∧ r < 204 := by
    refine ⟨(n - 204) / 204, (n - 204) % 204, ?_, Nat.mod_lt _ (by decide)⟩
    omega
  have hr_odd : r % 2 = 1 := by omega
  have hr_le : r ≤ 203 := by omega
  have hn_eq : n = (204 + r) + lam * 204 := by omega
  rcases odd_residue_classify r hr_odd hr_le with hcop | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨[1], ?_⟩
    rw [hn_eq]
    apply solves_one_of_coprime (n := (204 + r) + lam * 204)
    · omega
    · exact coprime_add_mul hcop
  · -- r = 3: 基点 n0 = 207, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 3) + lam * 204 = 207 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 207) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_207
  · -- r = 9: 基点 n0 = 213, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 9) + lam * 204 = 213 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 213) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_213
  · -- r = 15: 基点 n0 = 219, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 15) + lam * 204 = 219 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 219) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_219
  · -- r = 17: 基点 n0 = 221, m = 19
    refine ⟨List.range' 1 19, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 17) + lam * 204 = 221 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 221) (m := 19) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_221
  · -- r = 21: 基点 n0 = 225, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 21) + lam * 204 = 225 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 225) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_225
  · -- r = 27: 基点 n0 = 231, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 27) + lam * 204 = 231 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 231) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_231
  · -- r = 33: 基点 n0 = 237, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 33) + lam * 204 = 237 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 237) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_237
  · -- r = 39: 基点 n0 = 243, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 39) + lam * 204 = 243 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 243) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_243
  · -- r = 45: 基点 n0 = 249, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 45) + lam * 204 = 249 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 249) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_249
  · -- r = 51: 基点 n0 = 255, m = 55
    refine ⟨List.range' 1 55, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 51) + lam * 204 = 255 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 255) (m := 55) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_255
  · -- r = 57: 基点 n0 = 261, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 57) + lam * 204 = 261 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 261) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_261
  · -- r = 63: 基点 n0 = 267, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 63) + lam * 204 = 267 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 267) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_267
  · -- r = 69: 基点 n0 = 273, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 69) + lam * 204 = 273 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 273) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_273
  · -- r = 75: 基点 n0 = 279, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 75) + lam * 204 = 279 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 279) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_279
  · -- r = 81: 基点 n0 = 285, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 81) + lam * 204 = 285 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 285) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_285
  · -- r = 85: 基点 n0 = 289, m = 19
    refine ⟨List.range' 1 19, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 85) + lam * 204 = 289 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 289) (m := 19) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_289
  · -- r = 87: 基点 n0 = 291, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 87) + lam * 204 = 291 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 291) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_291
  · -- r = 93: 基点 n0 = 297, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 93) + lam * 204 = 297 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 297) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_297
  · -- r = 99: 基点 n0 = 303, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 99) + lam * 204 = 303 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 303) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_303
  · -- r = 105: 基点 n0 = 309, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 105) + lam * 204 = 309 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 309) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_309
  · -- r = 111: 基点 n0 = 315, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 111) + lam * 204 = 315 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 315) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_315
  · -- r = 117: 基点 n0 = 321, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 117) + lam * 204 = 321 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 321) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_321
  · -- r = 119: 基点 n0 = 323, m = 19
    refine ⟨List.range' 1 19, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 119) + lam * 204 = 323 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 323) (m := 19) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_323
  · -- r = 123: 基点 n0 = 327, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 123) + lam * 204 = 327 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 327) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_327
  · -- r = 129: 基点 n0 = 333, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 129) + lam * 204 = 333 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 333) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_333
  · -- r = 135: 基点 n0 = 339, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 135) + lam * 204 = 339 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 339) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_339
  · -- r = 141: 基点 n0 = 345, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 141) + lam * 204 = 345 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 345) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_345
  · -- r = 147: 基点 n0 = 351, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 147) + lam * 204 = 351 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 351) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_351
  · -- r = 153: 基点 n0 = 357, m = 55
    refine ⟨List.range' 1 55, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 153) + lam * 204 = 357 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 357) (m := 55) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_357
  · -- r = 159: 基点 n0 = 363, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 159) + lam * 204 = 363 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 363) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_363
  · -- r = 165: 基点 n0 = 369, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 165) + lam * 204 = 369 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 369) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_369
  · -- r = 171: 基点 n0 = 375, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 171) + lam * 204 = 375 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 375) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_375
  · -- r = 177: 基点 n0 = 381, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 177) + lam * 204 = 381 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 381) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_381
  · -- r = 183: 基点 n0 = 387, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 183) + lam * 204 = 387 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 387) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_387
  · -- r = 187: 基点 n0 = 391, m = 19
    refine ⟨List.range' 1 19, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 187) + lam * 204 = 391 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 391) (m := 19) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_391
  · -- r = 189: 基点 n0 = 393, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 189) + lam * 204 = 393 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 393) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_393
  · -- r = 195: 基点 n0 = 399, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 195) + lam * 204 = 399 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 399) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_399
  · -- r = 201: 基点 n0 = 405, m = 5
    refine ⟨List.range' 1 5, ?_⟩
    rw [hn_eq]
    have hEq : (204 + 201) + lam * 204 = 405 + (lam + 0) * 204 := by ring
    rw [hEq]
    exact solves_of_single_base (n0 := 405) (m := 5) (lam := lam + 0) (by norm_num) (by norm_num) (by norm_num) Crazy205Bridge.single_405

#print axioms reduced_one_eq
#print axioms rot_step_cast
#print axioms rot_iter_cast
#print axioms exists_mul_mod_eq_one_of_coprime
#print axioms single_one_of_coprime
#print axioms solves_one_of_coprime
#print axioms solves_of_single_base
#print axioms coprime_add_mul
#print axioms odd_residue_classify
#print axioms crazy205Target

end Crazy205Spec
