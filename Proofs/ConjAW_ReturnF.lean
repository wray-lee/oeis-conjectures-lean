import Proofs.ConjAW_ReturnBase

namespace ConjAW

/-!
Short-segment return certificate interface for general A.
The A=5, big=false case is a 9-step certificate table: stepwise
reachable-set checks, advance/finish inductions, and the
per-starting-sum facts. This file keeps the general skeleton
(`checkW`/`checkW_advance`/`runW_finish`, whose proofs are
alpha-independent) and states the return claim for short segments
as `retShortW`; the general proof comes from the Boxes/LemmaK
machinery and the total-degree recursion, so `returnW` keeps the
short-branch interface here.

Total-sum formula in general: one step sends Q to 2h-Q; D followed
by U lowers Q by 2; VU leaves it unchanged; each ED pair adds 2;
the final E gives 6-Q. Hence every segment satisfies
`z.sum + y.sum = 6`, independently of A.
-/

/-- Stepwise reachability check (corresponding to `w5Check`). -/
def checkW (p : specAW) (X Y : List (List ℕ)) (zero : Bool) : Prop :=
  ∀ x ∈ X, ∀ m ∈ rowsFW p x, nxW p m ∈ Y ∧ (zero = true → m = 0)

instance (p : specAW) (X Y : List (List ℕ)) (zero : Bool) : Decidable (checkW p X Y zero) := by
  unfold checkW; infer_instance

theorem checkW_advance {p : specAW} {X Y : List (List ℕ)} {zero : Bool}
    (hc : checkW p X Y zero) {x : List ℕ} {ms y : List ℕ} {ps : List specAW}
    (hx : x ∈ X) (h : runW (p::ps) x ms y) :
    ∃ m t, ms = m::t ∧ nxW p m ∈ Y ∧ (zero = true → m = 0) ∧ rowW p x m ∧
      runW ps (nxW p m) t y := by
  cases ms with
  | nil => simp [runW] at h
  | cons m t =>
    rw [runW] at h
    have a := hc x hx m (rowsFW_iff.mpr h.1)
    exact ⟨m,t,rfl,a.1,a.2,h⟩

theorem runW_finish {x ms y : List ℕ} (h : runW [] x ms y) : ms = [] ∧ x = y := by
  cases ms <;> simp_all [runW]

/-- End vectors with starting sum s (corresponding to `w5Start`). -/
def startW (A s : ℕ) : List (List ℕ) := (endsListW A).filter fun z => z.sum == s

#print axioms checkW_advance

theorem bandTotalW {A n : ℕ} {x ms y : List ℕ}
    (h : runW (edPairs A n ++ [specE A]) x ms y) :
    x.sum + y.sum + 2*n = 2*A := by
  induction n generalizing x ms with
  | zero =>
    cases ms with
    | nil => simp [edPairs, runW] at h
    | cons m t =>
      change rowW (specE A) x m ∧ runW [] (nxW (specE A) m) t y at h
      have e := step_sum h.1 (runW_finish h.2).2.symm
      simp only [specE] at e
      omega
  | succ n ih =>
    have e : edPairs A (n+1) ++ [specE A] = specE A :: specD A :: (edPairs A n ++ [specE A]) := by
      simp [edPairs, List.replicate_succ]
    rw [e] at h
    match ms with
    | [] | [_] => simp [runW] at h
    | m::l::t =>
      simp only [runW] at h
      have a := step_sum h.1 rfl
      have b := step_sum h.2.1 rfl
      have c := ih h.2.2
      simp only [specE, specD] at a b c
      omega

theorem segTotalW {A : ℕ} (hA : 2 ≤ A) {big : Bool} {z ms y : List ℕ}
    (h : runW (segSpecs A big) z ms y) : z.sum + y.sum = 6 := by
  cases big with
  | false =>
    change runW (specD A :: specU A :: (edPairs A (A-2) ++ [specE A])) z ms y at h
    match ms with
    | [] | [_] => simp [runW] at h
    | _::_::_ =>
      simp only [runW] at h
      have a := step_sum h.1 rfl
      have b := step_sum h.2.1 rfl
      have c := bandTotalW h.2.2
      simp only [specU, specD] at a b c
      omega
  | true =>
    change runW (specD A :: specU A :: specV A :: specU A :: (edPairs A (A-2) ++ [specE A])) z ms y at h
    match ms with
    | [] | [_] | [_,_] | [_,_,_] => simp [runW] at h
    | _::_::_::_::_ =>
      simp only [runW] at h
      have a := step_sum h.1 rfl
      have b := step_sum h.2.1 rfl
      have c := step_sum h.2.2.1 rfl
      have d := step_sum h.2.2.2.1 rfl
      have e := bandTotalW h.2.2.2.2
      simp only [specU, specD, specV] at a b c d e
      omega


/-- Sum-2 peeling: the D step sends the unique sum-2 state to the
    all-2 state (`stepD_sum2`); the U step forces mask 0 and sends
    it to the all-0 state (`stepDU_sum2`). -/

theorem stepD_sum2 {A : ℕ} {z : List ℕ} {m : ℕ}
    (hrow : rowW (specD A) z m) (hz : z.sum = 2)
    (hzlen : z.length = A + 1)
    (h0 : z[0]?.getD 0 = 1) (hA : z[A]?.getD 0 = 1)
    (hle : ∀ i < A + 1, z[i]?.getD 0 ≤ 2) :
    ∀ j < A, (nxW (specD A) m)[j]?.getD 0 = 2 := by
  intro j hj
  have hz0 : ∀ i < A + 1, z[i]?.getD 0 = if i = 0 ∨ i = A then 1 else 0 := by
    intro i hi
    by_cases hcase : i = 0 ∨ i = A
    · rcases hcase with rfl | rfl
      · simp [h0]
      · simp [hA]
    · simp only [hcase, if_false]
      have hsum : z.sum = ∑ t ∈ Finset.range (A + 1), z[t]?.getD 0 := by
        rw [sum_eq_sum_range, hzlen]
      have hsub : ({0, A, i} : Finset ℕ) ⊆ Finset.range (A + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]
        rcases hx with rfl | rfl | rfl <;> omega
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun t => z[t]?.getD 0) hsub
        (s := ({0, A, i} : Finset ℕ)) (t := Finset.range (A + 1))
        (fun t _ _ => Nat.zero_le _)
      have hi0 : i ≠ 0 := fun hh => hcase (Or.inl hh)
      have hiA : i ≠ A := fun hh => hcase (Or.inr hh)
      have hneAi : (A : ℕ) ≠ i := fun hh => hiA hh.symm
      have hnotmem : (0 : ℕ) ∉ ({A, i} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        push_neg
        exact ⟨fun hh => by omega, fun hh => hi0 hh.symm⟩
      rw [Finset.sum_insert hnotmem, Finset.sum_pair hneAi] at hpair
      omega
  have hrow2 := hrow.2.2
  have hout : ∀ i < A + 1, outW m i = if i = 0 ∨ i = A then 1 else 2 := by
    intro i hi
    have hi' : i < A + 1 := hi
    have e := hrow2 i (by simpa [specD] using hi)
    rw [hz0 i hi'] at e
    by_cases hcase : i = 0 ∨ i = A <;> simp [hcase] at e ⊢ <;> omega
  have hbit0 : ∀ i < A + 1, i ≠ 0 → i ≠ A → m.testBit (2*i) = true ∧ m.testBit (2*i+1) = true := by
    intro i hi hi0 hiA
    have ho := hout i hi
    simp only [hi0, hiA, false_or, if_false] at ho
    unfold outW at ho
    cases hb0 : m.testBit (2*i) <;> cases hb1 : m.testBit (2*i+1) <;> simp [hb0, hb1] at ho ⊢
  rw [nxW_getD (by simp [specD]; omega), inFW_eq_sum]
  have hterms : ∀ i ∈ Finset.range (specD A).1,
      ((m.testBit (2*i) && decide (i + (specD A).2.2 = j)).toNat +
       (m.testBit (2*i+1) && decide (i + (specD A).2.2 = j + 1)).toNat) =
      (if i = j then (m.testBit (2*j)).toNat else 0) +
      (if i = j + 1 then (m.testBit (2*(j+1)+1)).toNat else 0) := by
    intro i _
    by_cases hij : i = j
    · subst hij
      simp only [specD, Prod.fst, Prod.snd]
      simp
    · by_cases hij1 : i = j + 1
      · subst hij1
        have hne : ¬ (j + 1 = j) := by omega
        simp only [specD, Prod.fst, Prod.snd]
        simp [hne]
      · have hne1 : ¬ (i = j) := hij
        have hne2 : ¬ (i = j + 1) := hij1
        simp only [specD, Prod.fst, Prod.snd]
        simp [hne1, hne2, show ¬ (i = j) by omega, show ¬ (i = j + 1) by omega]
  rw [Finset.sum_congr rfl hterms, Finset.sum_add_distrib]
  have hsd1 : (specD A).1 = A + 1 := rfl
  rw [hsd1] at hterms ⊢
  have e1 : (∑ i ∈ Finset.range (A + 1),
      (if i = j then (m.testBit (2*j)).toNat else 0)) = (m.testBit (2*j)).toNat := by
    rw [Finset.sum_ite_eq' (Finset.range (A + 1)) j]
    simp [show j ∈ Finset.range (A + 1) from Finset.mem_range.mpr (by omega)]
  have e2 : (∑ i ∈ Finset.range (A + 1),
      (if i = j + 1 then (m.testBit (2*(j+1)+1)).toNat else 0)) = (m.testBit (2*(j+1)+1)).toNat := by
    rw [Finset.sum_ite_eq' (Finset.range (A + 1)) (j + 1)]
    simp [show j + 1 ∈ Finset.range (A + 1) from Finset.mem_range.mpr (by omega)]
  rw [e1, e2]
  have hjA : j ≠ A := by omega
  have hj1A : j + 1 ≠ A ∨ j + 1 = A := by omega
  have hbfront : m.testBit (2*0) = true := by
    have ho := hout 0 (by omega)
    simp only [show (0 : ℕ) = 0 ∨ 0 = A from Or.inl rfl, if_true] at ho
    unfold outW at ho
    have hbit1 : m.testBit (2*0+1) = false := by
      by_contra hb
      have hh := hrow.1.2 0 (by simp [specD]) 1 (by omega) (by simpa using hb)
      simp [specD] at hh
    rw [hbit1] at ho
    simp only [Bool.toNat_false, Nat.add_zero] at ho
    cases hb0 : m.testBit (2*0) with
    | false =>
      rw [hb0] at ho
      simp at ho
    | true => rfl
  by_cases hj1 : j + 1 = A
  · have hb1 : m.testBit (2*j) = true := by
      by_cases hj0 : j = 0
      · subst hj0; exact hbfront
      · exact (hbit0 j (by omega) hj0 (by omega)).1
    have hb2 : m.testBit (2*(j+1)+1) = true := by
      have ho := hout A (by omega)
      simp only [show A = 0 ∨ A = A from Or.inr rfl, if_true] at ho
      unfold outW at ho
      have hokA := hrow.1.2 A (by simp [specD]) 0 (by omega)
      have hbitA0 : m.testBit (2*A) = false := by
        by_contra hb
        have hh := hokA (by simpa using hb)
        simp [specD] at hh
      rw [hbitA0] at ho
      simp only [Bool.toNat_false, Nat.zero_add] at ho
      cases hb1 : m.testBit (2*A+1) with
      | false => simp [hb1] at ho
      | true =>
        have e : 2 * (j + 1) + 1 = 2 * A + 1 := by omega
        rw [e]; exact hb1
    rw [hb1, hb2]
    norm_num
  · have hb1 : m.testBit (2*j) = true := by
      by_cases hj0 : j = 0
      · subst hj0; exact hbfront
      · exact (hbit0 j (by omega) hj0 hjA).1
    have hb2 : m.testBit (2*(j+1)+1) = true := by
      by_cases hj1A : j + 1 = A
      · omega
      · by_cases hj10 : j + 1 = 0
        · omega
        · exact (hbit0 (j+1) (by omega) hj10 hj1A).2
    rw [hb1, hb2]
    norm_num

theorem stepU_alltwo {A : ℕ} {m : ℕ} (hA : 2 ≤ A)
    (hrow : rowW (specU A) (List.replicate A 2) m) : m = 0 := by
  have hlt : m < 2 ^ (2 * A) := by
    have h := hrow.1.1
    simp only [specU] at h
    exact h
  have hall : ∀ t < 2 * A, m.testBit t = false := by
    intro t ht
    obtain ⟨i, hi, rfl | rfl⟩ : ∃ i < A, t = 2*i ∨ t = 2*i+1 := by
      refine ⟨t / 2, by omega, ?_⟩
      omega
    · have hzi : (List.replicate A 2)[i]?.getD 0 = 2 := by
        simp [List.getElem?_replicate, hi]
      have ho := hrow.2.2 i (by simpa [specU] using hi)
      rw [hzi] at ho
      unfold outW at ho
      cases hb0 : m.testBit (2*i) <;> cases hb1 : m.testBit (2*i+1) <;> simp [hb0, hb1] at ho ⊢
    · have hzi : (List.replicate A 2)[i]?.getD 0 = 2 := by
        simp [List.getElem?_replicate, hi]
      have ho := hrow.2.2 i (by simpa [specU] using hi)
      rw [hzi] at ho
      unfold outW at ho
      cases hb0 : m.testBit (2*i) <;> cases hb1 : m.testBit (2*i+1) <;> simp [hb0, hb1] at ho ⊢
  have heq : m % 2 ^ (2 * A) = 0 := by
    apply Nat.eq_of_testBit_eq (x := m % 2 ^ (2 * A)) (y := 0)
    intro t
    by_cases ht : t < 2 * A
    · rw [Nat.testBit_mod_two_pow]
      simp [hall t ht, ht]
    · have e1 : (m % 2 ^ (2 * A)).testBit t = false := by
        apply Nat.testBit_eq_false_of_lt
        calc m % 2 ^ (2 * A) < 2 ^ (2 * A) := Nat.mod_lt _ (by positivity)
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [e1]
  rw [Nat.mod_eq_of_lt hlt] at heq
  exact heq

theorem stepDU_sum2 {A : ℕ} (hA : 2 ≤ A) {z : List ℕ} {m₁ m₂ : ℕ}
    (h₁ : rowW (specD A) z m₁) (h₂ : rowW (specU A) (nxW (specD A) m₁) m₂)
    (hzsum : z.sum = 2) (hzlen : z.length = A + 1)
    (h0 : z[0]?.getD 0 = 1) (hAe : z[A]?.getD 0 = 1)
    (hle : ∀ i < A + 1, z[i]?.getD 0 ≤ 2) :
    m₂ = 0 ∧ nxW (specU A) m₂ = List.replicate A 0 := by
  have hall : ∀ j < A, (nxW (specD A) m₁)[j]?.getD 0 = 2 :=
    stepD_sum2 h₁ hzsum hzlen h0 hAe hle
  have hstate : nxW (specD A) m₁ = List.replicate A 2 := by
    have hlen : (nxW (specD A) m₁).length = A := by simp [nxW_lengthW, specD]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < A
    · have hlt1 : i < (nxW (specD A) m₁).length := by rw [hlen]; exact hi
      have s1 : (nxW (specD A) m₁)[i]? = some 2 := by
        rw [List.getElem?_eq_getElem hlt1]
        congr 1
        have e1 := hall i hi
        rw [List.getElem?_eq_getElem hlt1] at e1
        simpa using e1
      have s2 : (List.replicate A 2)[i]? = some 2 := by
        simp [List.getElem?_replicate, hi]
      rw [s1, s2]
    · have e1 : (nxW (specD A) m₁)[i]? = none := by
        rw [List.getElem?_eq_none_iff]
        omega
      have e2 : (List.replicate A 2)[i]? = none := by
        rw [List.getElem?_eq_none_iff]
        simp; omega
      rw [e1, e2]
  rw [hstate] at h₂
  have hm : m₂ = 0 := stepU_alltwo hA h₂
  refine ⟨hm, ?_⟩
  subst hm
  apply List.ext_getElem?
  intro i
  by_cases hi : i < A
  · have hlt1 : i < (nxW (specU A) 0).length := by simp [nxW_lengthW, specU]; omega
    have e1 : (nxW (specU A) 0)[i]?.getD 0 = 0 := by
      rw [nxW_getD (by simp [specU]; omega)]
      simp [inFW, specU]
    have s1 : (nxW (specU A) 0)[i]? = some 0 := by
      rw [List.getElem?_eq_getElem hlt1]
      congr 1
      rw [List.getElem?_eq_getElem hlt1] at e1
      simpa using e1
    have s2 : (List.replicate A 0)[i]? = some 0 := by
      simp [List.getElem?_replicate, hi]
    rw [s1, s2]
  · have e1 : (nxW (specU A) 0)[i]? = none := by
      rw [List.getElem?_eq_none_iff]
      simp [nxW_lengthW, specU]; omega
    have e2 : (List.replicate A 0)[i]? = none := by
      rw [List.getElem?_eq_none_iff]
      simp; omega
    rw [e1, e2]

theorem stepV_allzero_row0 {A : ℕ} (hA : 2 ≤ A) {m : ℕ}
    (hrow : rowW (specV A) (List.replicate A 0) m) : False := by
  have hi : A - 1 < (specV A).1 := by simp only [specV]; omega
  have ho := hrow.2.2 (A - 1) hi
  have hzi : (List.replicate A 0)[A - 1]?.getD 0 = 0 := by
    simp [List.getElem?_replicate, show A - 1 < A by omega]
  rw [hzi] at ho
  unfold outW at ho
  simp only [Nat.zero_add] at ho
  have hbit0 : m.testBit (2 * (A - 1)) = true := by
    cases hb0 : m.testBit (2 * (A - 1)) <;>
      cases hb1 : m.testBit (2 * (A - 1) + 1) <;> simp [hb0, hb1] at ho ⊢
  have hh := hrow.1.2 (A - 1) hi 0 (by omega) (by simpa using hbit0)
  simp only [specV] at hh
  omega

/-- List form of the prefix identity (for the all-ones middle
    segment proof): the coupling bound and the prefix identity. -/

def prefW (z : List ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, z[i]?.getD 0

theorem eqK_t0 {v : ℕ} {z : List ℕ} {m : ℕ}
    (hrow : rowW (v + 1, v, 0) z m) {k : ℕ} (hk : k < v) :
    (nxW (v + 1, v, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
      (m.testBit (2 * (k + 1))).toNat =
    2 + (m.testBit (2 * k)).toNat := by
  rw [nxW_getD (by simp; omega), inFW_eq_sum]
  simp only [Prod.fst, Prod.snd, Nat.add_zero]
  have ev : ∀ i ∈ Finset.range (v + 1),
      ((m.testBit (2 * i) && decide (i = k)).toNat +
       (m.testBit (2 * i + 1) && decide (i = k + 1)).toNat) =
      (if i = k then (m.testBit (2 * k)).toNat else 0) +
      (if i = k + 1 then (m.testBit (2 * (k + 1) + 1)).toNat else 0) := by
    intro i _
    by_cases hik : i = k
    · subst hik; simp
    · by_cases hik1 : i = k + 1
      · subst hik1
        have hne : ¬ (k + 1 = k) := by omega
        simp [hne]
      · simp [hik, hik1, show ¬ (i = k) by omega, show ¬ (i = k + 1) by omega]
  rw [Finset.sum_congr rfl ev, Finset.sum_add_distrib]
  have e1 : (∑ i ∈ Finset.range (v + 1),
      (if i = k then (m.testBit (2 * k)).toNat else 0)) = (m.testBit (2 * k)).toNat := by
    rw [Finset.sum_ite_eq' (Finset.range (v + 1)) k]
    simp [show k ∈ Finset.range (v + 1) from Finset.mem_range.mpr (by omega)]
  have e2 : (∑ i ∈ Finset.range (v + 1),
      (if i = k + 1 then (m.testBit (2 * (k + 1) + 1)).toNat else 0)) =
      (m.testBit (2 * (k + 1) + 1)).toNat := by
    rw [Finset.sum_ite_eq' (Finset.range (v + 1)) (k + 1)]
    simp [show k + 1 ∈ Finset.range (v + 1) from Finset.mem_range.mpr (by omega)]
  rw [e1, e2]
  have hri := hrow.2.2 (k + 1) (by simp; omega)
  unfold outW at hri
  omega

/-- Row 0 at t=0: `bit(2*0+1)=0`, `z[0] + bit(2*0) = 2`, and
    `bit(2*0) <= 1`. -/

theorem row0_t0W {v : ℕ} {z : List ℕ} {m : ℕ}
    (hrow : rowW (v + 1, v, 0) z m) :
    z[0]?.getD 0 + (m.testBit 0).toNat = 2 ∧
      (m.testBit (2 * 0 + 1)).toNat = 0 ∧ (m.testBit 0).toNat ≤ 1 := by
  have hh := hrow.1.2 0 (by simp) 1 (by omega)
  have hfalse : m.testBit (2 * 0 + 1) = false := by
    by_contra hb
    have htrue : m.testBit (2 * 0 + 1) = true := by
      cases hcase : m.testBit (2 * 0 + 1) with
      | false => exact absurd hcase hb
      | true => rfl
    have hcon := hh (by simpa using htrue)
    simp at hcon
  have hb10 : (m.testBit (2 * 0 + 1)).toNat = 0 := by rw [hfalse]; rfl
  have h0 := hrow.2.2 0 (by simp)
  unfold outW at h0
  have e0 : (2 : ℕ) * 0 = 0 := by norm_num
  rw [e0] at h0
  have hb0le : (m.testBit 0).toNat ≤ 1 := by
    cases m.testBit 0 <;> simp
  have hb1le : (m.testBit 1).toNat ≤ 1 := by
    cases m.testBit 1 <;> simp
  have hb10' : (m.testBit 1).toNat = 0 := hb10
  have h0' : z[0]?.getD 0 + (m.testBit 0).toNat + (m.testBit 1).toNat = 2 := by
    have e1 : (0 : ℕ) + 1 = 1 := rfl
    rw [e1] at h0
    omega
  refine ⟨by omega, hb10, hb0le⟩

/-- Prefix identity at t=0: for 1<=j<=v-1,
    `prefW tau j + prefW z (j+1) + bit(2j) = 2*(j+1)`. -/

theorem couple_C2W {p : specAW} {z : List ℕ} {m : ℕ}
    (hrow : rowW p z m) {i : ℕ}
    (hlow : 1 ≤ i + p.2.2 ∧ i + p.2.2 - 1 < p.2.1)
    (hup : i + p.2.2 < p.2.1) (hi : i < p.1) :
    z[i]?.getD 0 + (m.testBit (2 * i)).toNat ≤ 2 := by
  have hri := hrow.2.2 i hi
  unfold outW at hri
  have hb1le : (m.testBit (2 * i + 1)).toNat ≤ 1 := by
    cases m.testBit (2 * i + 1) <;> simp
  by_cases hb1 : m.testBit (2 * i + 1) = true
  · have hh := hrow.1.2 i hi 1 (by omega) hb1
    omega
  · have hb1z : (m.testBit (2 * i + 1)).toNat = 0 := by
      cases hcase : m.testBit (2 * i + 1) with
      | false => rfl
      | true => exact absurd hcase hb1
    omega

theorem prefP_t0 {v : ℕ} {z tau : List ℕ} {m : ℕ}
    (hrow : rowW (v + 1, v, 0) z m) (hnx : tau = nxW (v + 1, v, 0) m)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ v - 1) :
    prefW tau j + prefW z (j + 1) + (m.testBit (2 * j)).toNat = 2 * (j + 1) := by
  subst hnx
  rw [prefW, prefW]
  have hsumZ : (∑ k ∈ Finset.range j,
      ((nxW (v + 1, v, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
        (m.testBit (2 * (k + 1))).toNat : ℤ))
      - (∑ k ∈ Finset.range j, ((m.testBit (2 * k)).toNat : ℤ))
      = ∑ k ∈ Finset.range j, (2 : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have e := eqK_t0 hrow (show k < v by omega)
    have eZ : ((nxW (v + 1, v, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
        (m.testBit (2 * (k + 1))).toNat : ℤ) -
        ((m.testBit (2 * k)).toNat : ℤ) = (2 : ℤ) := by
      have hcast : ((nxW (v + 1, v, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
            (m.testBit (2 * (k + 1))).toNat : ℤ) =
          (((nxW (v + 1, v, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
            (m.testBit (2 * (k + 1))).toNat : ℕ) : ℤ) := by push_cast; ring
      omega
    exact eZ
  have htelZ : (∑ k ∈ Finset.range j, ((m.testBit (2 * (k + 1))).toNat : ℤ))
      - (∑ k ∈ Finset.range j, ((m.testBit (2 * k)).toNat : ℤ))
      = ((m.testBit (2 * j)).toNat : ℤ) - ((m.testBit (2 * 0)).toNat : ℤ) := by
    have key : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((m.testBit (2 * (k + 1))).toNat : ℤ))
        - (∑ k ∈ Finset.range n, ((m.testBit (2 * k)).toNat : ℤ))
        = ((m.testBit (2 * n)).toNat : ℤ) - ((m.testBit (2 * 0)).toNat : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h := ih
        omega
    exact key j
  have hsplitZ : (∑ k ∈ Finset.range j,
        ((nxW (v + 1, v, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
          (m.testBit (2 * (k + 1))).toNat : ℤ))
      - (∑ k ∈ Finset.range j, ((m.testBit (2 * k)).toNat : ℤ))
      = ((∑ k ∈ Finset.range j, (nxW (v + 1, v, 0) m)[k]?.getD 0 : ℕ) : ℤ)
        + ((∑ k ∈ Finset.range j, z[k + 1]?.getD 0 : ℕ) : ℤ)
        + ((m.testBit (2 * j)).toNat : ℤ) - ((m.testBit (2 * 0)).toNat : ℤ) := by
    have eadd : (∑ k ∈ Finset.range j,
          ((nxW (v + 1, v, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
            (m.testBit (2 * (k + 1))).toNat : ℤ))
        = ((∑ k ∈ Finset.range j, (nxW (v + 1, v, 0) m)[k]?.getD 0 : ℕ) : ℤ)
          + ((∑ k ∈ Finset.range j, z[k + 1]?.getD 0 : ℕ) : ℤ)
          + (∑ k ∈ Finset.range j, ((m.testBit (2 * (k + 1))).toNat : ℤ)) := by
      push_cast
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [eadd]
    omega
  have hshiftN : (∑ k ∈ Finset.range (j + 1), z[k]?.getD 0)
      = z[0]?.getD 0 + ∑ k ∈ Finset.range j, z[k + 1]?.getD 0 := by
    rw [Finset.sum_range_succ', add_comm]
  have hrow0 := row0_t0W hrow
  have hz0b0 : z[0]?.getD 0 + (m.testBit 0).toNat = 2 := hrow0.1
  have hshiftZ : ((∑ k ∈ Finset.range j, z[k + 1]?.getD 0 : ℕ) : ℤ)
      = ((∑ k ∈ Finset.range (j + 1), z[k]?.getD 0 : ℕ) : ℤ) - ((z[0]?.getD 0 : ℕ) : ℤ) := by
    have hcast : ((∑ k ∈ Finset.range (j + 1), z[k]?.getD 0 : ℕ) : ℤ)
        = ((z[0]?.getD 0 : ℕ) : ℤ) + ((∑ k ∈ Finset.range j, z[k + 1]?.getD 0 : ℕ) : ℤ) := by
      exact_mod_cast hshiftN
    omega
  have h2j : (∑ k ∈ Finset.range j, (2 : ℤ)) = 2 * (j : ℤ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [h2j] at hsumZ
  rw [hsplitZ] at hsumZ
  have hgoalZ : (((∑ k ∈ Finset.range j, (nxW (v + 1, v, 0) m)[k]?.getD 0) +
      (∑ k ∈ Finset.range (j + 1), z[k]?.getD 0) + (m.testBit (2 * j)).toNat : ℕ) : ℤ)
      = 2 * (j : ℤ) + 2 := by
    have hcast : (((∑ k ∈ Finset.range j, (nxW (v + 1, v, 0) m)[k]?.getD 0) +
        (∑ k ∈ Finset.range (j + 1), z[k]?.getD 0) + (m.testBit (2 * j)).toNat : ℕ) : ℤ)
        = ((∑ k ∈ Finset.range j, (nxW (v + 1, v, 0) m)[k]?.getD 0 : ℕ) : ℤ) +
          ((∑ k ∈ Finset.range (j + 1), z[k]?.getD 0 : ℕ) : ℤ) +
          (((m.testBit (2 * j)).toNat : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast]
    have hz0b0Z : ((z[0]?.getD 0 : ℕ) : ℤ) + ((m.testBit 0).toNat : ℤ) = (2 : ℤ) := by
      exact_mod_cast hz0b0
    have hb0 : ((m.testBit (2 * 0)).toNat : ℤ) = ((m.testBit 0).toNat : ℤ) := rfl
    have hsp := hsplitZ
    have htel := htelZ
    have hsh := hshiftZ
    have hsum := hsumZ
    have htel2 := htelZ
    omega
  have hgoalN : (∑ k ∈ Finset.range j, (nxW (v + 1, v, 0) m)[k]?.getD 0) +
      (∑ k ∈ Finset.range (j + 1), z[k]?.getD 0) + (m.testBit (2 * j)).toNat = 2 * (j + 1) := by
    have h2 : (2 * (j : ℤ) + 2) = ((2 * (j + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h2] at hgoalZ
    exact_mod_cast hgoalZ
  exact hgoalN

/-- `List.ofFn` of the box vector recovers the original list. -/
theorem ofFn_boxVec {w : ℕ} {z : List ℕ} (hz : z.length = w) :
    List.ofFn (boxVec w z) = z := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_ofFn]
  by_cases hi : i < w
  · rw [dif_pos hi]
    have h2 : i < z.length := by rw [hz]; exact hi
    rw [List.getElem?_eq_getElem h2]
    simp [boxVec, List.getElem?_eq_getElem h2]
  · rw [dif_neg hi]
    symm
    rw [List.getElem?_eq_none_iff]
    omega

/-- List prefix sums agree with Fin prefix sums on `List.ofFn`. -/
theorem prefW_ofFn {w : ℕ} (s : Fin w → ℕ) {j : ℕ} (hj : j ≤ w) :
    prefW (List.ofFn s) j = pref s j := by
  unfold prefW pref
  have hfin : (∑ i : Fin w, if i.val < j then s i else 0)
      = ∑ i ∈ Finset.range w, (if i < j then (if h : i < w then s ⟨i, h⟩ else 0) else 0) := by
    have hrw := Fin.sum_univ_eq_sum_range
      (fun i => if i < j then (if h : i < w then s ⟨i, h⟩ else 0) else 0) w
    rw [← hrw]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : i.val < j
    · rw [if_pos hij, if_pos hij, dif_pos i.isLt]
    · rw [if_neg hij, if_neg hij]
  rw [hfin]
  have hsub : Finset.range j ⊆ Finset.range w := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  symm
  rw [Finset.sum_subset_zero_on_sdiff hsub (s₁ := Finset.range j) (s₂ := Finset.range w)]
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range] at hi
    have hgeo : ¬ i < j := by omega
    rw [if_neg hgeo]
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hiw : i < w := by omega
    rw [List.getElem?_ofFn, dif_pos hiw, if_pos hi, dif_pos hiw]
    simp

/-- List prefix sums agree with Fin prefix sums of the box vector. -/
theorem prefW_eq_pref {w : ℕ} {z : List ℕ} (hz : z.length = w) {j : ℕ}
    (hj : j ≤ w) :
    prefW z j = pref (boxVec w z) j := by
  conv_lhs => rw [← ofFn_boxVec hz]
  exact prefW_ofFn _ hj

/-- Prefix identity for the `t = 1` step `(w, w+1, 1)`, from `lemmaP_t1`. -/
theorem prefP_t1 {w : ℕ} {z tau : List ℕ} {m : ℕ}
    (hrow : rowW (w, w + 1, 1) z m) (hnx : tau = nxW (w, w + 1, 1) m)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ w) :
    prefW tau j + prefW z j + (m.testBit (2 * (j - 1))).toNat = 2 * j := by
  have hzlen : z.length = w := hrow.2.1
  have htaulen : tau.length = w + 1 := by
    rw [hnx]; simp [nxW_lengthW]
  subst hnx
  have hr := rowW_realised hrow
  have hfin := lemmaP_t1 hr hj1 hj2
  rw [prefW_eq_pref htaulen (by omega), prefW_eq_pref hzlen hj2]
  cases hb : m.testBit (2 * (j - 1)) <;> simp [bit, hb] at hfin ⊢
  · exact hfin
  · exact hfin

/-- Per-entry identity for the equal-width `t = 0` step `(w, w, 0)`. -/
theorem eqK_u {w : ℕ} {z : List ℕ} {m : ℕ}
    (hrow : rowW (w, w, 0) z m) {k : ℕ} (hk : k + 1 < w) :
    (nxW (w, w, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
      (m.testBit (2 * (k + 1))).toNat =
    2 + (m.testBit (2 * k)).toNat := by
  rw [nxW_getD (by simp; omega), inFW_eq_sum]
  simp only [Prod.fst, Prod.snd, Nat.add_zero]
  have ev : ∀ i ∈ Finset.range w,
      ((m.testBit (2 * i) && decide (i = k)).toNat +
       (m.testBit (2 * i + 1) && decide (i = k + 1)).toNat) =
      (if i = k then (m.testBit (2 * k)).toNat else 0) +
      (if i = k + 1 then (m.testBit (2 * (k + 1) + 1)).toNat else 0) := by
    intro i _
    by_cases hik : i = k
    · subst hik; simp
    · by_cases hik1 : i = k + 1
      · subst hik1
        have hne : ¬ (k + 1 = k) := by omega
        simp [hne]
      · simp [hik, hik1, show ¬ (i = k) by omega, show ¬ (i = k + 1) by omega]
  rw [Finset.sum_congr rfl ev, Finset.sum_add_distrib]
  have e1 : (∑ i ∈ Finset.range w,
      (if i = k then (m.testBit (2 * k)).toNat else 0)) = (m.testBit (2 * k)).toNat := by
    rw [Finset.sum_ite_eq' (Finset.range w) k]
    simp [show k ∈ Finset.range w from Finset.mem_range.mpr (by omega)]
  have e2 : (∑ i ∈ Finset.range w,
      (if i = k + 1 then (m.testBit (2 * (k + 1) + 1)).toNat else 0)) =
      (m.testBit (2 * (k + 1) + 1)).toNat := by
    rw [Finset.sum_ite_eq' (Finset.range w) (k + 1)]
    simp [show k + 1 ∈ Finset.range w from Finset.mem_range.mpr hk]
  rw [e1, e2]
  have hri := hrow.2.2 (k + 1) (by simp; omega)
  unfold outW at hri
  omega

/-- Row 0 for the equal-width `t = 0` step `(w, w, 0)`. -/
theorem row0_uW {w : ℕ} (hw : 0 < w) {z : List ℕ} {m : ℕ}
    (hrow : rowW (w, w, 0) z m) :
    z[0]?.getD 0 + (m.testBit 0).toNat = 2 ∧
      (m.testBit (2 * 0 + 1)).toNat = 0 ∧ (m.testBit 0).toNat ≤ 1 := by
  have hh := hrow.1.2 0 hw 1 (by omega)
  have hfalse : m.testBit (2 * 0 + 1) = false := by
    by_contra hb
    have htrue : m.testBit (2 * 0 + 1) = true := by
      cases hcase : m.testBit (2 * 0 + 1) with
      | false => exact absurd hcase hb
      | true => rfl
    have hcon := hh (by simpa using htrue)
    simp at hcon
  have hb10 : (m.testBit (2 * 0 + 1)).toNat = 0 := by rw [hfalse]; rfl
  have h0 := hrow.2.2 0 hw
  unfold outW at h0
  have e0 : (2 : ℕ) * 0 = 0 := by norm_num
  rw [e0] at h0
  have hb0le : (m.testBit 0).toNat ≤ 1 := by
    cases m.testBit 0 <;> simp
  have hb10' : (m.testBit 1).toNat = 0 := hb10
  have h0' : z[0]?.getD 0 + (m.testBit 0).toNat + (m.testBit 1).toNat = 2 := by
    have e1 : (0 : ℕ) + 1 = 1 := rfl
    rw [e1] at h0
    omega
  refine ⟨by omega, hb10, hb0le⟩

/-- Prefix identity for the equal-width `t = 0` step `(w, w, 0)`. -/
theorem prefP_u_t0 {w : ℕ} (hw : 0 < w) {z tau : List ℕ} {m : ℕ}
    (hrow : rowW (w, w, 0) z m) (hnx : tau = nxW (w, w, 0) m)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ w - 1) :
    prefW tau j + prefW z (j + 1) + (m.testBit (2 * j)).toNat = 2 * (j + 1) := by
  subst hnx
  rw [prefW, prefW]
  have hsumZ : (∑ k ∈ Finset.range j,
      ((nxW (w, w, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
        (m.testBit (2 * (k + 1))).toNat : ℤ))
      - (∑ k ∈ Finset.range j, ((m.testBit (2 * k)).toNat : ℤ))
      = ∑ k ∈ Finset.range j, (2 : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have e := eqK_u hrow (show k + 1 < w by omega)
    have eZ : ((nxW (w, w, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
        (m.testBit (2 * (k + 1))).toNat : ℤ) -
        ((m.testBit (2 * k)).toNat : ℤ) = (2 : ℤ) := by
      have hcast : ((nxW (w, w, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
            (m.testBit (2 * (k + 1))).toNat : ℤ) =
          (((nxW (w, w, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
            (m.testBit (2 * (k + 1))).toNat : ℕ) : ℤ) := by push_cast; ring
      omega
    exact eZ
  have htelZ : (∑ k ∈ Finset.range j, ((m.testBit (2 * (k + 1))).toNat : ℤ))
      - (∑ k ∈ Finset.range j, ((m.testBit (2 * k)).toNat : ℤ))
      = ((m.testBit (2 * j)).toNat : ℤ) - ((m.testBit (2 * 0)).toNat : ℤ) := by
    have key : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((m.testBit (2 * (k + 1))).toNat : ℤ))
        - (∑ k ∈ Finset.range n, ((m.testBit (2 * k)).toNat : ℤ))
        = ((m.testBit (2 * n)).toNat : ℤ) - ((m.testBit (2 * 0)).toNat : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h := ih
        omega
    exact key j
  have hsplitZ : (∑ k ∈ Finset.range j,
        ((nxW (w, w, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
          (m.testBit (2 * (k + 1))).toNat : ℤ))
      - (∑ k ∈ Finset.range j, ((m.testBit (2 * k)).toNat : ℤ))
      = ((∑ k ∈ Finset.range j, (nxW (w, w, 0) m)[k]?.getD 0 : ℕ) : ℤ)
        + ((∑ k ∈ Finset.range j, z[k + 1]?.getD 0 : ℕ) : ℤ)
        + ((m.testBit (2 * j)).toNat : ℤ) - ((m.testBit (2 * 0)).toNat : ℤ) := by
    have eadd : (∑ k ∈ Finset.range j,
          ((nxW (w, w, 0) m)[k]?.getD 0 + z[k + 1]?.getD 0 +
            (m.testBit (2 * (k + 1))).toNat : ℤ))
        = ((∑ k ∈ Finset.range j, (nxW (w, w, 0) m)[k]?.getD 0 : ℕ) : ℤ)
          + ((∑ k ∈ Finset.range j, z[k + 1]?.getD 0 : ℕ) : ℤ)
          + (∑ k ∈ Finset.range j, ((m.testBit (2 * (k + 1))).toNat : ℤ)) := by
      push_cast
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [eadd]
    omega
  have hshiftN : (∑ k ∈ Finset.range (j + 1), z[k]?.getD 0)
      = z[0]?.getD 0 + ∑ k ∈ Finset.range j, z[k + 1]?.getD 0 := by
    rw [Finset.sum_range_succ', add_comm]
  have hrow0 := row0_uW hw hrow
  have hz0b0 : z[0]?.getD 0 + (m.testBit 0).toNat = 2 := hrow0.1
  have hshiftZ : ((∑ k ∈ Finset.range j, z[k + 1]?.getD 0 : ℕ) : ℤ)
      = ((∑ k ∈ Finset.range (j + 1), z[k]?.getD 0 : ℕ) : ℤ) - ((z[0]?.getD 0 : ℕ) : ℤ) := by
    have hcast : ((∑ k ∈ Finset.range (j + 1), z[k]?.getD 0 : ℕ) : ℤ)
        = ((z[0]?.getD 0 : ℕ) : ℤ) + ((∑ k ∈ Finset.range j, z[k + 1]?.getD 0 : ℕ) : ℤ) := by
      exact_mod_cast hshiftN
    omega
  have h2j : (∑ k ∈ Finset.range j, (2 : ℤ)) = 2 * (j : ℤ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [h2j] at hsumZ
  rw [hsplitZ] at hsumZ
  have hgoalZ : (((∑ k ∈ Finset.range j, (nxW (w, w, 0) m)[k]?.getD 0) +
      (∑ k ∈ Finset.range (j + 1), z[k]?.getD 0) + (m.testBit (2 * j)).toNat : ℕ) : ℤ)
      = 2 * (j : ℤ) + 2 := by
    have hcast : (((∑ k ∈ Finset.range j, (nxW (w, w, 0) m)[k]?.getD 0) +
        (∑ k ∈ Finset.range (j + 1), z[k]?.getD 0) + (m.testBit (2 * j)).toNat : ℕ) : ℤ)
        = ((∑ k ∈ Finset.range j, (nxW (w, w, 0) m)[k]?.getD 0 : ℕ) : ℤ) +
          ((∑ k ∈ Finset.range (j + 1), z[k]?.getD 0 : ℕ) : ℤ) +
          (((m.testBit (2 * j)).toNat : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast]
    have hz0b0Z : ((z[0]?.getD 0 : ℕ) : ℤ) + ((m.testBit 0).toNat : ℤ) = (2 : ℤ) := by
      exact_mod_cast hz0b0
    have hb0 : ((m.testBit (2 * 0)).toNat : ℤ) = ((m.testBit 0).toNat : ℤ) := rfl
    have hsp := hsplitZ
    have htel := htelZ
    have hsh := hshiftZ
    have hsum := hsumZ
    have htel2 := htelZ
    omega
  have hgoalN : (∑ k ∈ Finset.range j, (nxW (w, w, 0) m)[k]?.getD 0) +
      (∑ k ∈ Finset.range (j + 1), z[k]?.getD 0) + (m.testBit (2 * j)).toNat = 2 * (j + 1) := by
    have h2 : (2 * (j : ℤ) + 2) = ((2 * (j + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h2] at hgoalZ
    exact_mod_cast hgoalZ
  exact hgoalN

#print axioms prefP_t1
#print axioms prefP_u_t0

theorem boxTotalW {w : ℕ} {z : List ℕ} (hl : z.length = w) :
    pref (boxVec w z) w = z.sum := by
  rw [← prefW_eq_pref hl le_rfl, sum_eq_sum_range, hl]; rfl

theorem inBoxC_of_endsW_sum3 {A : ℕ} (hA : 2 ≤ A) {z : List ℕ}
    (hz : endsW A z) (hs : z.sum = 3) :
    InBoxR A (A-2) (boxVec (Lvec A (A-2)) z) ∧
    InBoxC A (A-2) (boxVec (Lvec A (A-2)) z) := by
  have hk : A-2 < A := by omega
  have hv : vK A (A-2) = 0 := vK_eq_zero (by omega)
  have hl : Lvec A (A-2) = A+1 := by rw [Lvec_lt hk, if_pos (by omega)]
  have hq : Qk A (A-2) = 3 := by
    rw [Qk_R1a (by omega) (by omega) (by omega)]; omega
  have ho : loK A (A-2) = 1 := by unfold loK nK; rw [hl]; omega
  let s := boxVec (A+1) z
  have ht : pref s (A+1) = 3 := (boxTotalW hz.1).trans hs
  have h1 : pref s 1 = 1 := by
    rw [pref_succ s (show 0 < A+1 by omega), pref_zero, zero_add]; exact hz.2.1
  have ha : pref s A = 2 := by
    have e := pref_succ s (show A < A+1 by omega)
    rw [show s ⟨A,_⟩ = 1 from hz.2.2.1] at e; omega
  have b (j : ℕ) (hj : j ≤ A+1) :
      (Rlo A (A-2) j ≤ pref s j ∧ pref s j ≤ Rhi A (A-2) j) ∧
      (Clo A (A-2) j ≤ pref s j ∧ pref s j ≤ Chi A (A-2) j) := by
    have l : 1 ≤ j → 1 ≤ pref s j := fun h => h1.ge.trans (pref_mono h)
    have u : j ≤ A → pref s j ≤ 2 := fun h => (pref_mono h).trans ha.le
    simp only [Rlo,Rhi,Clo,Chi,if_pos hk,RloHalf,RhiHalf,CloHalf,ChiHalf,hv,
      show ¬ (0:ℕ) = 2 by decide, if_false,ho,hl,hq]
    have e := pref_zero s
    by_cases hj0 : j = 0
    · subst j; omega
    by_cases hjA : j = A
    · subst j; omega
    by_cases hjL : j = A+1
    · subst j; omega
    by_cases hj1 : j = 1
    · subst j; omega
    specialize l (by omega); specialize u (by omega); omega
  unfold InBoxR InBoxC
  rw [hl,hq]
  exact ⟨⟨ht,fun j hj => (b j hj).1⟩,⟨ht,fun j hj => (b j hj).2⟩⟩

theorem boxRangeW {A k n : ℕ} (hA : 2 ≤ A) {ps : List specAW} {z ms y : List ℕ}
    (h : runW ps z ms y) (hl : z.length = Lvec A k) (hn : k + ps.length = n)
    (hb : n ≤ 2*A-1) (hg : ∀ i < ps.length, ps[i]? = some (spec A (k+i))) :
    y.length = Lvec A n ∧
    (InBoxR A k (boxVec (Lvec A k) z) → InBoxR A n (boxVec (Lvec A n) y)) ∧
    (InBoxC A n (boxVec (Lvec A n) y) → InBoxC A k (boxVec (Lvec A k) z)) := by
  induction ps generalizing k z ms with
  | nil =>
    simp at hn; subst n
    rw [(runW_finish h).2] at hl ⊢; exact ⟨hl,id,id⟩
  | cons p ps ih =>
    have ep : p = spec A k := by simpa using hg 0 (by simp)
    subst p
    cases ms with
    | nil => simp [runW] at h
    | cons m ms =>
      simp only [runW] at h
      simp only [List.length_cons] at hn
      have hk : k < 2*A-1 := by omega
      obtain ⟨len,f,b⟩ := ih (k := k+1) h.2 nxW_lengthW (by omega) (by
        intro i hi
        simpa [Nat.add_assoc,Nat.add_comm 1] using hg (i+1) (by simp; omega))
      have r := rowW_realised_spec h.1
      exact ⟨len,fun a => f (FwdRHyp_of_box A hA k hk _ _ _ r a),
        fun a => BwdCHyp_of_box A hA k hk _ _ _ r (b a)⟩

set_option maxHeartbeats 1000000 in
theorem eq_onesW_of_inBoxR_end_inBoxC_zero {A : ℕ} (hA : 2 ≤ A) {w : List ℕ}
    (hl : w.length = Lvec A 0)
    (hr : InBoxR A (2*A-1) (boxVec (Lvec A (2*A-1)) w))
    (hc : InBoxC A 0 (boxVec (Lvec A 0) w)) : w = onesW A := by
  have he : Lvec A (2*A-1) = Lvec A 0 := by simpa using Lvec_symm A 0 (by omega)
  rw [he] at hr
  have hp (j : ℕ) (hj : j ≤ Lvec A 0) : pref (boxVec (Lvec A 0) w) j = j := by
    have r := hr.2 j hj
    have c := hc.2 j hj
    have l := cutWidthW_eq_Lvec0 hA
    unfold cutWidthW at l
    simp only [Rlo,Rhi,Clo,Chi,if_neg (show ¬ 2*A-1 < A by omega),
      if_pos (show 0 < A by omega),kMir,Nat.sub_self,he,CloHalf,ChiHalf,
      Qk_zero hA,loK,nK] at r c
    rcases vK_cases A 0 with hv|hv <;> simp [hv] at r c <;> omega
  apply List.ext_getElem
  · simp [onesW,hl,cutWidthW_eq_Lvec0 hA]
  intro i hi hi'
  rw [hl] at hi
  have e := pref_succ (boxVec (Lvec A 0) w) hi
  rw [hp _ hi, hp _ hi.le] at e
  have a : w[i]?.getD 0 = 1 := Nat.add_left_cancel e.symm
  simpa [onesW,List.getElem?_eq_getElem (show i < w.length by omega)] using a

theorem retShortW {A : ℕ} (hA : 2 ≤ A) {z y ms : List ℕ}
    (hz : endsW A z) (hy : endsW A y)
    (h : runW (segSpecs A false) z ms y) :
    z.sum + y.sum = 6 ∧
    (z.sum = 2 → ms[1]? = some 0) ∧
    (z.sum = 3 → runW ((segSpecs A false).take ((segSpecs A false).length - (A - 2)))
      z (ms.take ((segSpecs A false).length - (A - 2))) (onesW A)) := by
  obtain ⟨hlen, h0, hAe, hle⟩ := hz
  have hseg : segSpecs A false = specD A :: specU A ::
      (edPairs A (A - 2) ++ [specE A]) := by simp [segSpecs]
  refine ⟨segTotalW hA h, ?_, ?_⟩
  · intro hz2
    rw [hseg] at h
    match ms with
    | [] | [_] => simp [runW] at h
    | m₁ :: m₂ :: t =>
      simp only [runW] at h
      have hd := stepDU_sum2 hA h.1 h.2.1 hz2 hlen h0 hAe hle
      simp [hd.1]
  · intro hz3
    have len : (segSpecs A false).length = 2*A-1 := by simpa using segSpecs_length A hA false
    let c := (segSpecs A false).length - (A-2)
    have lc : c = A+1 := by unfold c; omega
    obtain ⟨w,f,b⟩ := runW_take (k := c) h
    have ld : ((segSpecs A false).drop c).length = A-2 := by rw [List.length_drop]; omega
    have lt : ((segSpecs A false).take c).length = A+1 := by rw [List.length_take]; omega
    have lz : z.length = Lvec A (A-2) := by rw [Lvec_lt (by omega),if_pos (by omega),hlen]
    obtain ⟨lw,fw,-⟩ := boxRangeW (n := 2*A-1) hA f lz (by omega) le_rfl (by
      intro i hi
      have e := shiftSpecs_false_get_spec hA (A-2+i) (by omega)
      unfold shiftSpecs at e
      rw [List.getElem?_append_right (by exact ld.le.trans (by omega)),ld,Nat.add_sub_cancel_left] at e
      exact e)
    have lw0 : w.length = Lvec A 0 := by rw [lw]; simpa using Lvec_symm A 0 (by omega)
    obtain ⟨-,-,bw⟩ := boxRangeW (n := A-2) hA b lw0 (by omega) (by omega) (by
      intro i hi
      have e := shiftSpecs_false_get_spec hA i (by omega)
      unfold shiftSpecs at e
      rw [List.getElem?_append_left (show i < ((segSpecs A false).drop c).length from hi)] at e
      rwa [Nat.zero_add])
    have sy := segTotalW hA h
    have ew := eq_onesW_of_inBoxR_end_inBoxC_zero hA lw0
      (fw (inBoxC_of_endsW_sum3 hA ⟨hlen,h0,hAe,hle⟩ hz3).1)
      (bw (inBoxC_of_endsW_sum3 hA hy (by omega)).2)
    subst w; exact f

#print axioms runW_finish
#print axioms retShortW
end ConjAW
