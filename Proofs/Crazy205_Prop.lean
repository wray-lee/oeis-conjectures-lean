import Proofs.Crazy205_Reduce
import Mathlib.Data.List.GetD

/-!
Mella-Pasotti Crazy Knight Conjecture 2.3 (k=205 残留) 的 same-E 传播.

论文 Thm 2.4 仅给出存在性形式, 本节证明更强的
同 E 形式: E ⊆ [1,n] 且 Single n (reduced n k E) 蕴含任意 λ ≥ 0 时
Single (n + λ*(k-1)) (reduced (n + λ*(k-1)) k E).

证明只用 0 < n, k-1 ≤ n, E 的元素落在 [1,n]; 不需要奇偶性, E 的顺序与无重无关。

核心是每加 q=k-1 步的插入公式 (step_old/step_new): 新点 y ∈ [n+1, n+q]
映回 y-q; 旧点 d 的新映像在旧映像 > n-q 时插入对应新点, 否则不变.
-/

namespace Crazy205Spec

theorem theta_cases {n q d : Nat} (hn : 0 < n) (hq : q ≤ n) (hd : d ≤ n) (hd0 : 1 ≤ d) :
    ((d - 1 + n - q) % n + 1) =
      (if q ≤ d - 1 then d - q else d + n - q) := by
  obtain ⟨u, hu⟩ : ∃ u, d = u + 1 := ⟨d - 1, by omega⟩
  subst hu
  simp only [Nat.add_sub_cancel]
  by_cases h : q ≤ u
  · rw [if_pos (by simpa using h)]
    have h1 : u + n - q = (u - q) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show u - q < n by omega)]
    omega
  · rw [if_neg (by simpa using h)]
    have h' : u < q := Nat.lt_of_not_ge h
    have h2 : u + n - q < n := by omega
    have h3 : u + 1 + n - q = (u + n - q) + 1 := by omega
    rw [Nat.mod_eq_of_lt h2, h3]

theorem theta_eq {n k d : Nat} (hn : 0 < n) (hq : k - 1 ≤ n) (hd : 1 ≤ d) (hd' : d ≤ n) :
    theta n k d = (if k - 1 ≤ d - 1 then d - (k - 1) else d + n - (k - 1)) :=
  theta_cases hn hq hd' hd

theorem omegaE_mem {k : Nat} {E : List Nat} {d : Nat}
    (hE : E ≠ []) (hmem : d ∈ E) : omegaE k E d ∈ E := by
  unfold omegaE
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (List.length_pos_iff.mpr hE))]
  exact List.getElem_mem (Nat.mod_lt _ (List.length_pos_iff.mpr hE))

theorem step_new {n k : Nat} {E : List Nat} (hn : 0 < n) (hq : k - 1 ≤ n)
    (hsub : ∀ e ∈ E, e ≤ n) {y : Nat} (hy1 : n < y) (hy2 : y ≤ n + (k - 1)) :
    reduced (n + (k - 1)) k E y = y - (k - 1) := by
  have hyE : y ∉ E := fun h => by have := hsub y h; omega
  have hcont : E.contains y = false := by
    simp [List.contains_iff_mem, hyE]
  unfold reduced
  rw [hcont]
  simp only [Bool.false_eq_true, if_false]
  have hqN : k - 1 ≤ n + (k - 1) := by omega
  have htheta := theta_eq (n := n + (k - 1)) (k := k) (d := y) (by omega) hqN (show 1 ≤ y by omega) hy2
  rw [htheta, if_pos (show k - 1 ≤ y - 1 by omega)]

theorem step_old {n k : Nat} {E : List Nat} (hn : 0 < n) (hq : k - 1 ≤ n)
    (hpos : ∀ e ∈ E, 1 ≤ e) (hsub : ∀ e ∈ E, e ≤ n)
    {d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    reduced (n + (k - 1)) k E d =
      (if n - (k - 1) < reduced n k E d then reduced n k E d + (k - 1)
       else reduced n k E d) := by
  by_cases hc : E.contains d = true
  · have hdE : d ∈ E := by simpa using hc
    have hmem : omegaE k E d ∈ E := omegaE_mem (List.ne_nil_of_mem hdE) hdE
    have hle : omegaE k E d ≤ n := hsub _ hmem
    have hge : 1 ≤ omegaE k E d := hpos _ hmem
    have hold : reduced n k E d = theta n k (omegaE k E d) := by
      unfold reduced; rw [if_pos hc]
    have hnew : reduced (n + (k - 1)) k E d = theta (n + (k - 1)) k (omegaE k E d) := by
      unfold reduced; rw [if_pos hc]
    rw [hnew, hold,
      theta_eq (n := n + (k - 1)) (k := k) (d := omegaE k E d) (by omega) (by omega) hge (by omega),
      theta_eq (n := n) (k := k) (d := omegaE k E d) hn hq hge hle]
    by_cases hc1 : k - 1 ≤ (omegaE k E d) - 1
    · rw [if_pos hc1, if_pos hc1]
      have hcond : ¬ n - (k - 1) < omegaE k E d - (k - 1) := by omega
      rw [if_neg hcond]
    · rw [if_neg hc1, if_neg hc1]
      have hcond : n - (k - 1) < omegaE k E d + n - (k - 1) := by
        have h' : omegaE k E d - 1 < k - 1 := Nat.lt_of_not_ge hc1
        omega
      rw [if_pos hcond]
      omega
  · have hcont : E.contains d = false := by
      have hdE : d ∉ E := by simpa using hc
      simp [List.contains_iff_mem, hdE]
    have hold : reduced n k E d = theta n k d := by
      unfold reduced; rw [hcont]; simp only [Bool.false_eq_true, if_false]
    have hnew : reduced (n + (k - 1)) k E d = theta (n + (k - 1)) k d := by
      unfold reduced; rw [hcont]; simp only [Bool.false_eq_true, if_false]
    rw [hnew, hold,
      theta_eq (n := n + (k - 1)) (k := k) (d := d) (by omega) (by omega) hd1 (by omega),
      theta_eq (n := n) (k := k) (d := d) hn hq hd1 hd2]
    by_cases hc1 : k - 1 ≤ d - 1
    · rw [if_pos hc1, if_pos hc1]
      have hcond : ¬ n - (k - 1) < d - (k - 1) := by omega
      rw [if_neg hcond]
    · rw [if_neg hc1, if_neg hc1]
      have hcond : n - (k - 1) < d + n - (k - 1) := by
        have h' : d - 1 < k - 1 := Nat.lt_of_not_ge hc1
        omega
      rw [if_pos hcond]
      omega



-- 追加段占位 (构建在主模块中完成): orbit 协同与单步传播在 Crazy205_Prop 中实现


theorem orbit_old_mem {n k : Nat} {E : List Nat} (hn : 0 < n)
    {a : Nat} (ha1 : 1 ≤ a) (ha2 : a ≤ n) (t : Nat) :
    1 ≤ orbitIter (reduced n k E) t a ∧ orbitIter (reduced n k E) t a ≤ n := by
  induction t with
  | zero => exact ⟨ha1, ha2⟩
  | succ t _ih => rw [orbitIter]; exact reduced_bound hn

/-- Single 给出满射: 每个旧点都有旧域内的前驱 (取异点出发, t=0 不可能). -/
theorem exists_pred {n k : Nat} {E : List Nat} (hn : 0 < n)
    (h : Single n (reduced n k E)) {x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ n) :
    ∃ p, 1 ≤ p ∧ p ≤ n ∧ reduced n k E p = x := by
  by_cases hn1 : n = 1
  · subst hn1
    have hb := reduced_bound (n := 1) (k := k) (E := E) (d := 1) (by omega)
    exact ⟨1, by omega, by omega, by omega⟩
  · by_cases hxn : x = 1
    · subst hxn
      obtain ⟨t, ht⟩ := h 2 (by omega) (by omega) 1 (by omega) (by omega)
      cases t with
      | zero => simp only [orbitIter] at ht; omega
      | succ s =>
        exact ⟨orbitIter (reduced n k E) s 2,
          (orbit_old_mem hn (show 1 ≤ 2 by omega) (by omega) s).1,
          (orbit_old_mem hn (show 1 ≤ 2 by omega) (by omega) s).2, ht⟩
    · obtain ⟨t, ht⟩ := h 1 (by omega) (by omega) x hx1 hx2
      cases t with
      | zero => exact (hxn ht.symm).elim
      | succ s =>
        exact ⟨orbitIter (reduced n k E) s 1,
          (orbit_old_mem hn (show 1 ≤ 1 by omega) (by omega) s).1,
          (orbit_old_mem hn (show 1 ≤ 1 by omega) (by omega) s).2, ht⟩

/-- 新轨道在旧点上模拟旧轨道: 每步旧迭代对应一步 (不插入) 或两步 (经新点) 新迭代. -/
theorem sim_old {n k : Nat} {E : List Nat} (hn : 0 < n) (hq : k - 1 ≤ n)
    (hpos : ∀ e ∈ E, 1 ≤ e) (hsub : ∀ e ∈ E, e ≤ n)
    {a : Nat} (ha1 : 1 ≤ a) (ha2 : a ≤ n) :
    ∀ s : Nat, ∃ T, orbitIter (reduced (n + (k - 1)) k E) T a =
      orbitIter (reduced n k E) s a := by
  intro s
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨T, hT⟩ := ih
    have hxs1 : 1 ≤ orbitIter (reduced n k E) s a :=
      (orbit_old_mem hn ha1 ha2 s).1
    have hxs2 : orbitIter (reduced n k E) s a ≤ n :=
      (orbit_old_mem hn ha1 ha2 s).2
    have hstep := step_old hn hq hpos hsub hxs1 hxs2
    by_cases hbig : n - (k - 1) < reduced n k E (orbitIter (reduced n k E) s a)
    · rw [if_pos hbig] at hstep
      have hb1 : 1 ≤ reduced n k E (orbitIter (reduced n k E) s a) :=
        (reduced_bound hn).1
      have hb2 : reduced n k E (orbitIter (reduced n k E) s a) ≤ n :=
        (reduced_bound hn).2
      have hnew := step_new hn hq hsub
        (y := reduced n k E (orbitIter (reduced n k E) s a) + (k - 1))
        (by omega) (by omega)
      refine ⟨T + 2, ?_⟩
      have e1 : orbitIter (reduced (n + (k - 1)) k E) (T + 1) a =
          reduced n k E (orbitIter (reduced n k E) s a) + (k - 1) := by
        rw [orbit_add, hT]; exact hstep
      show orbitIter (reduced (n + (k - 1)) k E) (T + 2) a = _
      rw [orbit_add, orbit_add, hT]
      simp only [orbitIter]
      rw [hstep, hnew, Nat.add_sub_cancel]
    · rw [if_neg hbig] at hstep
      refine ⟨T + 1, ?_⟩
      rw [orbit_add, hT]; exact hstep

/-- 单步传播: n → n + (k-1), 同一 E. -/
theorem single_step {n k : Nat} {E : List Nat} (hn : 0 < n) (hq : k - 1 ≤ n)
    (hpos : ∀ e ∈ E, 1 ≤ e) (hsub : ∀ e ∈ E, e ≤ n)
    (h : Single n (reduced n k E)) :
    Single (n + (k - 1)) (reduced (n + (k - 1)) k E) := by
  intro i hi1 hi2 j hj1 hj2
  obtain ⟨a, c, ha1, ha2, hc⟩ : ∃ a c, 1 ≤ a ∧ a ≤ n ∧
      orbitIter (reduced (n + (k - 1)) k E) c i = a := by
    by_cases hi_old : i ≤ n
    · exact ⟨i, 0, hi1, hi_old, rfl⟩
    · have higt : n < i := Nat.lt_of_not_ge hi_old
      exact ⟨i - (k - 1), 1, by omega, by omega,
        step_new hn hq hsub higt hi2⟩
  by_cases hj_old : j ≤ n
  · obtain ⟨s, hs⟩ := h a ha1 ha2 j hj1 hj_old
    obtain ⟨T, hT⟩ := sim_old hn hq hpos hsub ha1 ha2 s
    refine ⟨c + T, ?_⟩
    rw [orbit_add, hc, hT]; exact hs
  · have hjgt : n < j := Nat.lt_of_not_ge hj_old
    obtain ⟨p, hp1, hp2, hp⟩ := exists_pred hn h
      (x := j - (k - 1)) (by omega) (by omega)
    obtain ⟨s, hs⟩ := h a ha1 ha2 p hp1 hp2
    obtain ⟨T, hT⟩ := sim_old hn hq hpos hsub ha1 ha2 s
    have hstepp := step_old hn hq hpos hsub hp1 hp2
    have hbig : n - (k - 1) < reduced n k E p := by rw [hp]; omega
    rw [if_pos hbig] at hstepp
    refine ⟨c + (T + 1), ?_⟩
    rw [orbit_add, orbit_add, hc, hT]
    simp only [orbitIter]
    rw [show orbitIter (reduced n k E) s a = p from hs, hstepp, hp]
    exact Nat.sub_add_cancel (show k - 1 ≤ j by omega)

/-- 主定理 (same-E 传播): 任意 λ. 假设只取插入论证所需部分:
0 < n, k-1 ≤ n, E 元素落在 [1,n]; 不需要奇偶、顺序与无重. -/
theorem prop_sameE {n k : Nat} {E : List Nat} (hn : 0 < n) (hq : k - 1 ≤ n)
    (hpos : ∀ e ∈ E, 1 ≤ e) (hsub : ∀ e ∈ E, e ≤ n) :
    Single n (reduced n k E) →
      ∀ lam : Nat, Single (n + lam * (k - 1)) (reduced (n + lam * (k - 1)) k E) := by
  intro h lam
  induction lam with
  | zero => simpa using h
  | succ lam ih =>
    have hn' : 0 < n + lam * (k - 1) := by omega
    have hq' : k - 1 ≤ n + lam * (k - 1) := by omega
    have hsub' : ∀ e ∈ E, e ≤ n + lam * (k - 1) :=
      fun e he => by have hh := hsub e he; omega
    have key := single_step (n := n + lam * (k - 1)) (k := k) (E := E)
      hn' hq' hpos hsub' ih
    have heq : n + (lam + 1) * (k - 1) = (n + lam * (k - 1)) + (k - 1) := by
      show n + Nat.succ lam * (k - 1) = (n + lam * (k - 1)) + (k - 1)
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [heq]; exact key

/-- H 形式推论: E ⊆ [1,n] (元素范围合取). -/
theorem prop_sameE_mem {n k : Nat} {E : List Nat} (hn : 0 < n) (hq : k - 1 ≤ n)
    (hmem : ∀ e ∈ E, 1 ≤ e ∧ e ≤ n) :
    Single n (reduced n k E) →
      ∀ lam : Nat, Single (n + lam * (k - 1)) (reduced (n + lam * (k - 1)) k E) :=
  prop_sameE hn hq (fun e he => (hmem e he).1) (fun e he => (hmem e he).2)

/-- 初段形式推论: E = List.range' 1 m, m ≤ n. -/
theorem prop_sameE_range' {n k m : Nat} (hn : 0 < n) (hq : k - 1 ≤ n) (hm : m ≤ n) :
    Single n (reduced n k (List.range' 1 m)) →
      ∀ lam : Nat, Single (n + lam * (k - 1))
        (reduced (n + lam * (k - 1)) k (List.range' 1 m)) :=
  prop_sameE_mem hn hq (fun e he => by
    rw [List.mem_range'] at he; omega)

/-- k = 205 形式: n ≥ 205 时 204 ≤ n 自动满足 hq. -/
theorem prop_sameE_205 {n m : Nat} (hn : 0 < n) (h205 : 205 ≤ n) (hm : m ≤ n) :
    Single n (reduced n 205 (List.range' 1 m)) →
      ∀ lam : Nat, Single (n + lam * 204)
        (reduced (n + lam * 204) 205 (List.range' 1 m)) :=
  prop_sameE_range' hn (by omega) hm

#print axioms single_step
#print axioms prop_sameE
#print axioms prop_sameE_range'

end Crazy205Spec
