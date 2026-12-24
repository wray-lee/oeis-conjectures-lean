import Proofs.LehmerPin_Const
import Proofs.LehmerPin_Ident
import Proofs.LehmerPin_Merge
import Proofs.LehmerPin_Join
import Proofs.LehmerLast

/-!
# The shape of the limits

A limit of homomesic combinations is a multiple of the comparison of the last two letters, plus a
function of the pattern without the next-to-last letter, plus a function of the pattern without the
last letter (`exists_decomp`).
-/

open Finset

namespace LehmerLim

section
variable {k : ℕ} {c : Equiv.Perm (Fin k) → ℂ} {q q' : Fin k}

lemma ordAdj_order {v : Fin k} (hv : v ≠ q) {w w' : Fin k → ℝ} (hw : Function.Injective w)
    (hw' : Function.Injective w') (h : ∀ i j, i ≠ q → j ≠ q → (w i < w j ↔ w' i < w' j)) (t : ℤ) :
    ordAdj v q t w = ordAdj v q t w' := by
  refine ordOf_eq_of_lt_iff fun i j => ?_
  by_cases hi : i = q <;> by_cases hj : j = q
  · simp [hi, hj]
  · simp only [hi, hj, if_true, if_false, Prod.Lex.toLex_lt_toLex, h v j hv hj, hw.eq_iff, hw'.eq_iff]
  · simp only [hi, hj, if_true, if_false, Prod.Lex.toLex_lt_toLex, h i v hi hv, hw.eq_iff, hw'.eq_iff]
  · simp only [hi, hj, if_false, Prod.Lex.toLex_lt_toLex, h i j hi hj, hw.eq_iff, hw'.eq_iff]

lemma jmp_order {v : Fin k} (hv : v ≠ q) {w w' : Fin k → ℝ} (hw : Function.Injective w)
    (hw' : Function.Injective w') (h : ∀ i j, i ≠ q → j ≠ q → (w i < w j ↔ w' i < w' j)) :
    jmp c v q w = jmp c v q w' := by
  unfold jmp; rw [ordAdj_order hv hw hw' h, ordAdj_order hv hw hw' h]

lemma botC_order {w w' : Fin k → ℝ} (h : ∀ i j, i ≠ q → j ≠ q → (w i < w j ↔ w' i < w' j)) :
    botC c q w = botC c q w' := by
  unfold botC
  congr 1
  refine ordOf_eq_of_lt_iff fun i j => ?_
  by_cases hi : i = q <;> by_cases hj : j = q
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, if_false, WithBot.coe_lt_coe, h i j hi hj]

/-- Jumps that ignore the letter `q'` depend only on the order of the letters other than `q'`. -/
lemma jmp_off (hqq : q ≠ q') {v : Fin k} (hv : v ≠ q) (hv' : v ≠ q')
    (hJ : ∀ w w' : Fin k → ℝ, Function.Injective w → Function.Injective w' →
      (∀ i, i ≠ q → i ≠ q' → w i = w' i) → jmp c v q w = jmp c v q w')
    {w w' : Fin k → ℝ} (hw : Function.Injective w) (hw' : Function.Injective w')
    (h : ∀ i j, i ≠ q' → j ≠ q' → (w i < w j ↔ w' i < w' j)) : jmp c v q w = jmp c v q w' := by
  obtain ⟨t, ht⟩ := exists_far w w'
  have ha : ∀ i, w i < t := fun i => (abs_lt.mp (ht i).1).2
  have ha' : ∀ i, w' i < t := fun i => (abs_lt.mp (ht i).2).2
  have i1 : Function.Injective (Function.update w q' t) := inj_update hw fun i _ => (ha i).ne
  have i2 : Function.Injective (Function.update w' q' t) := inj_update hw' fun i _ => (ha' i).ne
  rw [hJ w _ hw i1 fun i _ hi => (Function.update_of_ne hi _ _).symm,
    hJ w' _ hw' i2 fun i _ hi => (Function.update_of_ne hi _ _).symm]
  refine jmp_order hv i1 i2 fun i j _ _ => ?_
  by_cases hi : i = q' <;> by_cases hj : j = q'
  · simp [hi, hj]
  · rw [hi, Function.update_self, Function.update_self, Function.update_of_ne hj,
      Function.update_of_ne hj]
    exact iff_of_false (ha j).not_gt (ha' j).not_gt
  · rw [hj, Function.update_self, Function.update_self, Function.update_of_ne hi,
      Function.update_of_ne hi]
    exact iff_of_true (ha i) (ha' i)
  · rw [Function.update_of_ne hi, Function.update_of_ne hj, Function.update_of_ne hi,
      Function.update_of_ne hj]
    exact h i j hi hj

end

section
variable {m : ℕ} {c : Equiv.Perm (Fin (m + 2)) → ℂ}

/-- The part that ignores the next-to-last letter. -/
noncomputable def prtR (c : Equiv.Perm (Fin (m + 2)) → ℂ) (π : Equiv.Perm (Fin (m + 2))) : ℂ :=
  botC c (Fin.last m).castSucc (rw' π)

/-- The part that ignores the last letter. -/
noncomputable def prtL (c : Equiv.Perm (Fin (m + 2)) → ℂ) (π : Equiv.Perm (Fin (m + 2))) : ℂ :=
  ∑ v ∈ univ \ {Fin.last (m + 1), (Fin.last m).castSucc}, jmp c v (Fin.last m).castSucc (rw' π) *
    (if rw' π v < rw' π (Fin.last m).castSucc then 1 else 0)

lemma prtR_off {π π' : Equiv.Perm (Fin (m + 2))}
    (h : LehmerLast.AgreeOff (Fin.castSucc (Fin.last m)) π π') : prtR c π = prtR c π' :=
  botC_order fun i j hi hj => by rw [rw'_lt, rw'_lt]; exact h i j hi hj

lemma prtL_off (h1 : Jin c (Fin.last m).castSucc (Fin.last (m + 1)))
    {π π' : Equiv.Perm (Fin (m + 2))} (h : LehmerLast.AgreeOff (Fin.last (m + 1)) π π') :
    prtL c π = prtL c π' := by
  have h' : ∀ i j, i ≠ Fin.last (m + 1) → j ≠ Fin.last (m + 1) →
      (rw' π i < rw' π j ↔ rw' π' i < rw' π' j) := fun i j hi hj => by
    rw [rw'_lt, rw'_lt]; exact h i j hi hj
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ≠ Fin.last (m + 1) ∧ v ≠ (Fin.last m).castSucc := by simpa using hv
  rw [jmp_off ne_slots hv'.2 hv'.1 (h1 v hv'.2 hv'.1) (rw'_inj π) (rw'_inj π') h']
  simp only [h' v _ hv'.1 ne_slots]

lemma eq_parts (π : Equiv.Perm (Fin (m + 2))) :
    c π = (if π (Fin.last (m + 1)) < π (Fin.castSucc (Fin.last m)) then
      jmp c (Fin.last (m + 1)) (Fin.last m).castSucc (rw' π) else 0) + prtR c π + prtL c π := by
  have h := step_two (c := c) ne_slots (rw'_inj π)
  rw [ordOf_rw'] at h
  rw [h]
  simp only [prtR, prtL, rw'_lt]

/-- The splitting that is used for the last step of the classical argument. -/
theorem split_of_jin (h1 : Jin c (Fin.last m).castSucc (Fin.last (m + 1)))
    (h2 : Jin c (Fin.last (m + 1)) (Fin.last m).castSucc) : LehmerLast.Split c := by
  refine ⟨fun π => jmp c (Fin.last (m + 1)) (Fin.last m).castSucc (rw' π), prtR c, prtL c,
    fun π π' h => ?_, fun π π' h => prtR_off h, fun π π' h => prtL_off h1 h, eq_parts⟩
  beta_reduce
  rw [jmp_kapP h1 h2 (rw'_inj π), jmp_kapP h1 h2 (rw'_inj π')]
  congr 1
  refine ordOf_eq_of_lt_iff fun i j => ?_
  rw [rw'_lt, rw'_lt]
  exact h _ _ (Fin.castSucc_lt_last _).ne (Fin.castSucc_lt_last _).ne

/-- Functions that ignore one slot are functions of the pattern without this letter. -/
lemma exists_delP {s : Fin (m + 2)} {f : Equiv.Perm (Fin (m + 2)) → ℂ}
    (hf : ∀ π π', LehmerLast.AgreeOff s π π' → f π = f π') :
    ∃ β : Equiv.Perm (Fin (m + 1)) → ℂ, ∀ π, f π = β (delP s π) := by
  have h : Function.FactorsThrough f (delP s) := by
    intro π π' h
    refine hf π π' fun a b ha hb => ?_
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb
    have key : ∀ π : Equiv.Perm (Fin (m + 2)), (delP s π a < delP s π b ↔
        π (s.succAbove a) < π (s.succAbove b)) := by
      intro π
      have h3 : delP s π = ordOf fun i => rw' π (s.succAbove i) :=
        ordOf_eq_of_lt_iff fun i j => by rw [rw'_lt]
      have h4 : Function.Injective fun i => rw' π (s.succAbove i) :=
        (rw'_inj π).comp Fin.succAbove_right_injective
      rw [h3, ordOf_lt_real h4, rw'_lt]
    rw [← key, ← key, h]
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff f).mp h
  exact ⟨e, fun π => congrFun he π⟩

end

/-- The two conditions on the jumps, for a component of a state without pinned pairs. -/
lemma jin_of_mrg {m : ℕ} {c : Equiv.Perm (Fin (m + 2)) → ℂ}
    (h : ∀ e, (e = 1 ∨ e = 2) → ∀ (b : Fin (m + 2) → ℤ) (q q' : Fin (m + 2)), (q : ℕ) + e = m + 2 →
      (q' : ℕ) + 3 = m + 2 + e → b q' ≠ 0 → mrgD 2 c (fun i => ch (b i)) q 1 = 0) :
    Jin c (Fin.last m).castSucc (Fin.last (m + 1)) ∧
      Jin c (Fin.last (m + 1)) (Fin.last m).castSucc := by
  have l1 : (Fin.last m).castSucc ∈ lastS (m + 2) 2 := by rw [mem_lastS]; simp
  have l2 : Fin.last (m + 1) ∈ lastS (m + 2) 2 := by rw [mem_lastS]; simp
  have l3 : ∀ v : Fin (m + 2), v ≠ (Fin.last m).castSucc → v ≠ Fin.last (m + 1) →
      v ∉ lastS (m + 2) 2 := by
    intro v h1 h2 h3
    rw [mem_lastS] at h3
    have h4 : (v : ℕ) ≠ m := fun h => h1 (Fin.ext h)
    have h5 : (v : ℕ) ≠ m + 1 := fun h => h2 (Fin.ext h)
    have := v.2
    omega
  constructor
  · intro v hv hv' w w' hw hw' hww
    have := jump_indep l1 l2 ne_slots (fun b hb => h 2 (Or.inr rfl) b _ _ (by simp) (by simp) hb)
      (l3 v hv hv') hw hw' hww
    unfold jmp
    linear_combination -this
  · intro v hv hv' w w' hw hw' hww
    have := jump_indep l2 l1 ne_slots.symm
      (fun b hb => h 1 (Or.inl rfl) b _ _ (by simp) (by simp) hb) (l3 v hv' hv) hw hw' hww
    unfold jmp
    linear_combination -this

lemma fourW_zero (k : ℕ) : fourW k 0 = 0 := by
  funext j a
  by_cases hj : j = k
  · subst hj
    exact (dite_eq_left rfl).trans (by unfold Tc; simp)
  · exact dite_eq_right hj

/-- The comparison of the last two letters. -/
def cmp2 {m : ℕ} (π : Equiv.Perm (Fin (m + 2))) : ℂ :=
  if π (Fin.last (m + 1)) < π (Fin.castSucc (Fin.last m)) then 1 else 0

/-- The shape of the coefficient vectors whose state satisfies the balance condition. -/
theorem exists_decomp {m : ℕ} (hm : 1 ≤ m) {c : Equiv.Perm (Fin (m + 2)) → ℂ}
    (hc : BalZero (m + 2) (fourW (m + 2) c)) :
    ∃ (t : ℂ) (β β' : Equiv.Perm (Fin (m + 1)) → ℂ), ∀ π, c π =
      t * cmp2 π + β (delP (Fin.last m).castSucc π) + β' (delP (Fin.last (m + 1)) π) := by
  have hc' : BalZero (m + 2) (fourW (m + 2) c - fourW 2 0) := by rwa [fourW_zero, sub_zero]
  obtain ⟨h1, h2⟩ := jin_of_mrg fun e he b q q' hq hq' hb =>
    (mrg_zero (by omega) le_rfl (by omega) hc' he 1).1 b q q' hq hq' hb
  obtain ⟨β, hβ⟩ := exists_delP (f := prtR c) fun π π' h => prtR_off h
  obtain ⟨β', hβ'⟩ := exists_delP (f := prtL c) fun π π' h => prtL_off h1 h
  refine ⟨kapP c 1, β, β', fun π => ?_⟩
  rw [← hβ, ← hβ', cmp2, mul_ite, mul_one, mul_zero]
  conv_lhs => rw [eq_parts (c := c) π, jmp_kapP h1 h2 (rw'_inj π), kapP_const h1 h2 hc _ 1]

end LehmerLim
