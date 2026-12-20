import Proofs.Crazy205_Reduce
import Proofs.Crazy_Probe
import Proofs.Crazy205_Base
import Mathlib.Data.List.Range
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
计数桥: `Crazy_Probe.seWalk` 的计数证书推出 `Crazy205_Reduce.Single`。

* `step_eq_reduced`：初段 `E = List.range' 1 m` 时, `seStep n 205 m` 在 [1,n] 上
  与 `reduced n 205 E` 逐点相等 (Probe 的 theta/omega 与 Spec/Reduce 的
  theta/omegaE 在初段上化简为同一公式; 一般 `d` 上需要 `1 ≤ d`, 见报告中的反例).
* `single_of_seWalk`：若 `seWalk n k m n` 访问 n 个互异点且第 n 步回到 1,
  则 `reduced` 在 [1,n] 上是单圈.
-/

namespace Crazy205Bridge
open CrazyProbe Crazy205Spec

theorem range'_nodup' (m : Nat) : (List.range' 1 m).Nodup :=
  List.nodup_range' (s := 1) (n := m)

theorem mem_range1 {x m : Nat} : x ∈ List.range' 1 m ↔ 1 ≤ x ∧ x ≤ m := by
  simp only [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

theorem idxOf_range1 {x m : Nat} (hx : x ∈ List.range' 1 m) :
    (List.range' 1 m).idxOf x = x - 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
  have hlen : (List.range' 1 m).length = m := List.length_range'
  have hi' : i < (List.range' 1 m).length := by rw [hlen]; exact hi
  have h1 : (List.range' 1 m).idxOf ((List.range' 1 m)[i]'hi') = i :=
    (range'_nodup' m).idxOf_getElem i hi'
  rw [List.getElem_range'] at h1
  rw [h1]
  omega

theorem omegaE_range1 {k m d : Nat} (hm : 0 < m) (hd : d ∈ List.range' 1 m) :
    Crazy205Spec.omegaE k (List.range' 1 m) d = ((d - 1 + (k - 1)) % m) + 1 := by
  have hlen : (List.range' 1 m).length = m := List.length_range'
  have hidx : (List.range' 1 m).idxOf d = d - 1 := idxOf_range1 hd
  have hlt : (d - 1 + (k - 1)) % m < (List.range' 1 m).length := by
    rw [hlen]; exact Nat.mod_lt _ hm
  unfold Crazy205Spec.omegaE
  rw [hidx]
  have hmod : ((d - 1) + (k - 1)) % (List.range' 1 m).length = (d - 1 + (k - 1)) % m := by
    rw [hlen]
  rw [hmod, List.getD_eq_getElem _ _ hlt, List.getElem_range']
  ring

theorem theta_probe_eq_spec {n k x : Nat} (hx : 1 ≤ x) :
    CrazyProbe.theta n k x = Crazy205Spec.theta n k x := by
  unfold CrazyProbe.theta Crazy205Spec.theta
  have e : x - 1 + n - (k - 1) = x + n - (k - 1) - 1 := by omega
  rw [e]

theorem omega_ge_one (k m d : Nat) : 1 ≤ omega k m d := by
  unfold omega; omega

theorem step_eq_reduced {n k m d : Nat} (hm : 0 < m) (hd1 : 1 ≤ d) :
    seStep n k m d = reduced n k (List.range' 1 m) d := by
  have harg1 : 1 ≤ (if d ≤ m then omega k m d else d) := by
    by_cases hle : d ≤ m
    · rw [if_pos hle]; exact omega_ge_one k m d
    · rw [if_neg hle]; exact hd1
  have harg2 : 1 ≤ (if (List.range' 1 m).contains d = true then Crazy205Spec.omegaE k (List.range' 1 m) d else d) := by
    by_cases hc : (List.range' 1 m).contains d = true
    · rw [if_pos hc]
      have hmem : d ∈ List.range' 1 m := by simpa using hc
      have hmem2 : Crazy205Spec.omegaE k (List.range' 1 m) d ∈ List.range' 1 m := by
        rw [omegaE_range1 hm hmem]
        exact mem_range1.mpr ⟨by omega, by
          have hlt : (d - 1 + (k - 1)) % m < m := Nat.mod_lt _ hm
          omega⟩
      exact (mem_range1.mp hmem2).1
    · rw [if_neg hc]; exact hd1
  unfold seStep reduced
  rw [theta_probe_eq_spec harg1]
  by_cases hle : d ≤ m
  · rw [if_pos hle]
    have hmem : d ∈ List.range' 1 m := mem_range1.mpr ⟨hd1, hle⟩
    have hcont : (List.range' 1 m).contains d = true := by simp [hmem]
    rw [if_pos hcont, omegaE_range1 hm hmem]
    rfl
  · rw [if_neg hle]
    have hnotmem : d ∉ List.range' 1 m := fun h => hle (mem_range1.mp h).2
    have hcont : (List.range' 1 m).contains d = false := by
      exact Bool.eq_false_iff.mpr (List.contains_iff_mem.not.mpr hnotmem)
    have hne : ¬ ((List.range' 1 m).contains d = true) := by
      rw [hcont]; simp
    rw [if_neg hne]

theorem step_eq_reduced_on {n k m : Nat} (hm : 0 < m) :
    ∀ d ∈ List.range' 1 n, seStep n k m d = reduced n k (List.range' 1 m) d :=
  fun d hd => step_eq_reduced hm (mem_range1.mp hd).1

theorem seWalk_fst_succ (n k m t : Nat) :
    (seWalk n k m (t + 1)).1 =
      (if (seWalk n k m t).1.contains (seWalk n k m t).2 then (seWalk n k m t).1
       else (seWalk n k m t).2 :: (seWalk n k m t).1) := rfl

theorem seWalk_snd_succ (n k m t : Nat) :
    (seWalk n k m (t + 1)).2 = seStep n k m (seWalk n k m t).2 := rfl

theorem seWalk_snd_eq (n k m t : Nat) :
    (seWalk n k m t).2 = orbitIter (seStep n k m) t 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [seWalk_snd_succ, ih]
    rfl

theorem orbit_mem {g : Nat → Nat} {n a : Nat}
    (hg : ∀ d ∈ List.range' 1 n, g d ∈ List.range' 1 n)
    (ha : a ∈ List.range' 1 n) (t : Nat) :
    orbitIter g t a ∈ List.range' 1 n := by
  induction t with
  | zero => exact ha
  | succ t ih => exact hg _ ih

theorem orbit_eq_of_step_eq_on {f g : Nat → Nat} {n : Nat}
    (hfg : ∀ d ∈ List.range' 1 n, f d = g d)
    (hg : ∀ d ∈ List.range' 1 n, g d ∈ List.range' 1 n)
    {a : Nat} (ha : a ∈ List.range' 1 n) (t : Nat) :
    orbitIter f t a = orbitIter g t a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show f (orbitIter f t a) = g (orbitIter g t a)
    rw [ih]
    exact hfg _ (orbit_mem hg ha t)

theorem seWalk_fst_subset {n k m : Nat} (hn : 0 < n)
    (hstep : ∀ d ∈ List.range' 1 n, seStep n k m d ∈ List.range' 1 n) (t : Nat) :
    (seWalk n k m t).1 ⊆ List.range' 1 n := by
  induction t with
  | zero => simp [seWalk]
  | succ t ih =>
    rw [seWalk_fst_succ]
    intro x hx
    by_cases hc : (seWalk n k m t).1.contains (seWalk n k m t).2 = true
    · rw [if_pos hc] at hx; exact ih hx
    · rw [if_neg hc] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [seWalk_snd_eq]
        exact orbit_mem hstep (mem_range1.mpr ⟨by omega, by omega⟩) t
      · exact ih hx

theorem seWalk_fst_nodup {n k m : Nat} (t : Nat) : (seWalk n k m t).1.Nodup := by
  induction t with
  | zero => simp [seWalk]
  | succ t ih =>
    rw [seWalk_fst_succ]
    by_cases hc : (seWalk n k m t).1.contains (seWalk n k m t).2 = true
    · rw [if_pos hc]; exact ih
    · rw [if_neg hc, List.nodup_cons]
      constructor
      · intro hmem
        have htrue : (seWalk n k m t).1.contains (seWalk n k m t).2 = true := by simp [hmem]
        exact hc htrue
      · exact ih

theorem single_of_seWalk {n k m : Nat} (hn : 0 < n) (hm : 0 < m)
    (hwalk : (seWalk n k m n).1.length = n ∧ (seWalk n k m n).2 = 1) :
    Single n (reduced n k (List.range' 1 m)) := by
  have hstepred : ∀ d ∈ List.range' 1 n,
      reduced n k (List.range' 1 m) d ∈ List.range' 1 n := by
    intro d _
    have hb := reduced_bound (n := n) (k := k) (E := List.range' 1 m) (d := d) hn
    exact mem_range1.mpr ⟨hb.1, hb.2⟩
  have hstep : ∀ d ∈ List.range' 1 n, seStep n k m d ∈ List.range' 1 n := by
    intro d hd
    rw [step_eq_reduced hm (mem_range1.mp hd).1]; exact hstepred d hd
  have hEq : ∀ d ∈ List.range' 1 n,
      seStep n k m d = reduced n k (List.range' 1 m) d := step_eq_reduced_on hm
  have hsub : (seWalk n k m n).1 ⊆ List.range' 1 n := seWalk_fst_subset hn hstep n
  have hnodup := seWalk_fst_nodup (n := n) (k := k) (m := m) n
  have hcard1 : (seWalk n k m n).1.toFinset.card = n := by
    rw [List.toFinset_card_of_nodup hnodup, hwalk.1]
  have hcard2 : (List.range' 1 n).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup (range'_nodup' n), List.length_range']
  have hfin_eq : (seWalk n k m n).1.toFinset = (List.range' 1 n).toFinset := by
    apply Finset.eq_of_subset_of_card_le _ _
    · intro x hx
      simp only [List.mem_toFinset] at hx ⊢
      exact hsub hx
    · rw [hcard1, hcard2]
  have hmem : ∀ x, 1 ≤ x → x ≤ n → x ∈ (seWalk n k m n).1 := by
    intro x hx1 hxn
    have hx : x ∈ (List.range' 1 n).toFinset :=
      List.mem_toFinset.mpr (mem_range1.mpr ⟨hx1, hxn⟩)
    rw [← hfin_eq] at hx
    exact List.mem_toFinset.mp hx
  have hhit : ∀ x, 1 ≤ x → x ≤ n → ∃ s, s ≤ n ∧ orbitIter (seStep n k m) s 1 = x := by
    intro x hx1 hxn
    have hxmem := hmem x hx1 hxn
    have key : ∀ t : Nat, x ∈ (seWalk n k m t).1 →
        ∃ s, s ≤ t ∧ orbitIter (seStep n k m) s 1 = x := by
      intro t
      induction t with
      | zero => intro h; simp [seWalk] at h
      | succ t ih =>
        intro h
        rw [seWalk_fst_succ] at h
        by_cases hc : (seWalk n k m t).1.contains (seWalk n k m t).2 = true
        · rw [if_pos hc] at h
          obtain ⟨s, hs, he⟩ := ih h
          exact ⟨s, by omega, he⟩
        · rw [if_neg hc] at h
          simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact ⟨t, by omega, (seWalk_snd_eq n k m t).symm⟩
          · obtain ⟨s, hs, he⟩ := ih h
            exact ⟨s, by omega, he⟩
    exact key n hxmem
  have hone : orbitIter (seStep n k m) n 1 = 1 := by
    rw [← seWalk_snd_eq]; exact hwalk.2
  intro i hi1 hin j hj1 hjn
  obtain ⟨s, hsn, hs⟩ := hhit i hi1 hin
  obtain ⟨t, htn, ht⟩ := hhit j hj1 hjn
  have hi' : i ∈ List.range' 1 n := mem_range1.mpr ⟨hi1, hin⟩
  have hshift : orbitIter (seStep n k m) (n - s + t) i =
      orbitIter (seStep n k m) (n + t) 1 := by
    calc orbitIter (seStep n k m) (n - s + t) i
        = orbitIter (seStep n k m) (n - s + t) (orbitIter (seStep n k m) s 1) := by rw [hs]
      _ = orbitIter (seStep n k m) (s + (n - s + t)) 1 := (orbit_add _ _ _ _).symm
      _ = orbitIter (seStep n k m) (n + t) 1 := by
          rw [show s + (n - s + t) = n + t by omega]
  have hper : orbitIter (seStep n k m) (n + t) 1 = orbitIter (seStep n k m) t 1 := by
    rw [orbit_add, hone]
  refine ⟨n - s + t, ?_⟩
  have heq : orbitIter (reduced n k (List.range' 1 m)) (n - s + t) i =
      orbitIter (seStep n k m) (n - s + t) i :=
    (orbit_eq_of_step_eq_on hEq hstepred hi' _).symm
  rw [heq, hshift, hper, ht]

set_option maxRecDepth 100000

theorem single_213 : Single 213 (reduced 213 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se213
theorem single_219 : Single 219 (reduced 219 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se219
theorem single_225 : Single 225 (reduced 225 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se225
theorem single_231 : Single 231 (reduced 231 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se231
theorem single_237 : Single 237 (reduced 237 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se237
theorem single_243 : Single 243 (reduced 243 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se243
theorem single_249 : Single 249 (reduced 249 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se249
theorem single_261 : Single 261 (reduced 261 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se261
theorem single_267 : Single 267 (reduced 267 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se267
theorem single_273 : Single 273 (reduced 273 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se273
theorem single_279 : Single 279 (reduced 279 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se279
theorem single_285 : Single 285 (reduced 285 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se285
theorem single_289 : Single 289 (reduced 289 205 (List.range' 1 19)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se289
theorem single_291 : Single 291 (reduced 291 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se291
theorem single_297 : Single 297 (reduced 297 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se297
theorem single_303 : Single 303 (reduced 303 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se303
theorem single_309 : Single 309 (reduced 309 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se309
theorem single_315 : Single 315 (reduced 315 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se315
theorem single_321 : Single 321 (reduced 321 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se321
theorem single_323 : Single 323 (reduced 323 205 (List.range' 1 19)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se323
theorem single_327 : Single 327 (reduced 327 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se327
theorem single_333 : Single 333 (reduced 333 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se333
theorem single_339 : Single 339 (reduced 339 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se339
theorem single_345 : Single 345 (reduced 345 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se345
theorem single_351 : Single 351 (reduced 351 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se351
theorem single_357 : Single 357 (reduced 357 205 (List.range' 1 55)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se357
theorem single_363 : Single 363 (reduced 363 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se363
theorem single_369 : Single 369 (reduced 369 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se369
theorem single_375 : Single 375 (reduced 375 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se375
theorem single_381 : Single 381 (reduced 381 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se381
theorem single_387 : Single 387 (reduced 387 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se387
theorem single_391 : Single 391 (reduced 391 205 (List.range' 1 19)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se391
theorem single_393 : Single 393 (reduced 393 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se393
theorem single_399 : Single 399 (reduced 399 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se399
theorem single_405 : Single 405 (reduced 405 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) Crazy205Base.se405

theorem se207 : (seWalk 207 205 5 207).1.length = 207 ∧
    (seWalk 207 205 5 207).2 = 1 := by decide
theorem se221 : (seWalk 221 205 19 221).1.length = 221 ∧
    (seWalk 221 205 19 221).2 = 1 := by decide
theorem se255 : (seWalk 255 205 55 255).1.length = 255 ∧
    (seWalk 255 205 55 255).2 = 1 := by decide

theorem single_207 : Single 207 (reduced 207 205 (List.range' 1 5)) :=
  single_of_seWalk (by norm_num) (by norm_num) se207
theorem single_221 : Single 221 (reduced 221 205 (List.range' 1 19)) :=
  single_of_seWalk (by norm_num) (by norm_num) se221
theorem single_255 : Single 255 (reduced 255 205 (List.range' 1 55)) :=
  single_of_seWalk (by norm_num) (by norm_num) se255

#print axioms step_eq_reduced
#print axioms single_of_seWalk
#print axioms single_213
#print axioms single_289
#print axioms single_357
#print axioms single_405
#print axioms se207
#print axioms se221
#print axioms se255
#print axioms single_207
#print axioms single_221
#print axioms single_255

end Crazy205Bridge
