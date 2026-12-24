import Proofs.LehmerPin_Count
import Proofs.LehmerDen_Defs

/-!
# Counts for coefficients that ignore one of the last two letters

`delP q π` is the pattern of `π` without the letter at the slot `q`. If the last two letters are
adjacent and one of them is ignored, the count is the classical count minus a boundary term.
-/

open Finset

namespace LehmerLim

/-- The pattern without the letter at the slot `q`. -/
def delP {m : ℕ} (q : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) :=
  ordOf fun i => π (q.succAbove i)

open Classical in
/-- The occurrences of a classical pattern whose last letter is at the last place. -/
noncomputable def occEnd {m n : ℕ} (pat : Equiv.Perm (Fin (m + 1))) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun f : Fin (m + 1) → Fin n =>
    LehmerHomomesy.isOccGen pat (fun _ => false) σ f ∧ (f (Fin.last m) : ℕ) + 1 = n).card

/-! ### Counts as sums over increasing words of places -/

lemma ordOf_lt' {k : ℕ} {α : Type*} [LinearOrder α] {w : Fin k → α} (hw : Function.Injective w)
    (a b : Fin k) : ordOf w a < ordOf w b ↔ w a < w b := by
  have hs : StrictMono (w ∘ Tuple.sort w) :=
    (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
  have := hs.lt_iff_lt (a := (Tuple.sort w)⁻¹ a) (b := (Tuple.sort w)⁻¹ b)
  simpa [ordOf] using this.symm

lemma delP_ordOf {m n : ℕ} (q : Fin (m + 1)) {w : Fin (m + 1) → Fin n}
    (hw : Function.Injective w) : delP q (ordOf w) = ordOf fun i => w (q.succAbove i) := by
  have h1 : Function.Injective fun i => w (q.succAbove i) :=
    hw.comp Fin.succAbove_right_injective
  have h2 : Function.Injective fun i => ordOf w (q.succAbove i) :=
    (ordOf w).injective.comp Fin.succAbove_right_injective
  exact perm_eq_of_lt_iff fun a b => by
    rw [ordOf_lt' h1, delP, ordOf_lt' h2, ordOf_lt' hw]

open Classical in
/-- A sum over patterns and occurrences is a sum over increasing words of places. -/
lemma sum_occ {k n : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (σ : Equiv.Perm (Fin n))
    (P : Equiv.Perm (Fin k) → (Fin k → Fin n) → Prop) (Q : (Fin k → Fin n) → Prop)
    [∀ pat, DecidablePred (P pat)] [DecidablePred Q]
    (h : ∀ pat f, P pat f ↔ (StrictMono f ∧ Q f) ∧ ∀ a b, σ (f a) < σ (f b) ↔ pat a < pat b) :
    ∑ pat, c pat * ((univ.filter (P pat)).card : ℂ) =
      ∑ f : Fin k → Fin n, if StrictMono f ∧ Q f then c (ordOf fun i => σ (f i)) else 0 := by
  have h1 : ∀ pat, c pat * ((univ.filter (P pat)).card : ℂ) =
      ∑ f : Fin k → Fin n, if P pat f then c pat else 0 := fun pat => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl fun pat _ => h1 pat, sum_comm]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : StrictMono f ∧ Q f
  · have hi : Function.Injective fun i => σ (f i) := σ.injective.comp hf.1.injective
    rw [if_pos hf, sum_eq_single (ordOf fun i => σ (f i))]
    · rw [if_pos ((h _ _).mpr ⟨hf, fun a b => (ordOf_lt' hi a b).symm⟩)]
    · intro pat _ hne
      rw [if_neg]
      intro hP
      exact hne (perm_eq_of_lt_iff fun a b => by rw [ordOf_lt' hi, ((h _ _).mp hP).2 a b])
    · intro hm; exact absurd (mem_univ _) hm
  · rw [if_neg hf]
    exact sum_eq_zero fun pat _ => if_neg fun hP => hf ((h _ _).mp hP).1

open Classical in
lemma sum_class {k n : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (σ : Equiv.Perm (Fin n)) :
    ∑ pat, c pat * (LehmerHomomesy.occClassical pat σ : ℂ) =
      ∑ f : Fin k → Fin n, if StrictMono f ∧ True then c (ordOf fun i => σ (f i)) else 0 := by
  rw [← sum_occ c σ (fun pat f => LehmerHomomesy.isOccGen pat (fun _ => false) σ f) (fun _ => True)
    fun pat f => ⟨fun h => ⟨⟨h.1, trivial⟩, h.2.2⟩, fun h => ⟨h.1.1, by simp, h.2⟩⟩]
  refine sum_congr rfl fun pat _ => ?_
  unfold LehmerHomomesy.occClassical LehmerHomomesy.occGen
  congr!

open Classical in
lemma sum_adj {k n : ℕ} (hk : 2 ≤ k) (c : Equiv.Perm (Fin k) → ℂ) (σ : Equiv.Perm (Fin n)) :
    ∑ pat, c pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj k) σ : ℂ) =
      ∑ f : Fin k → Fin n, if StrictMono f ∧ adjIdx hk f then c (ordOf fun i => σ (f i)) else 0 := by
  rw [← sum_occ c σ (fun pat f => LehmerHomomesy.isOccGen pat (LehmerAdj.lastAdj k) σ f)
    (adjIdx hk) fun pat f => ⟨fun h =>
      ⟨⟨h.1, ((isOccGen_lastAdj_iff hk pat σ h.1).mp h).2⟩, h.2.2⟩, fun h =>
      (isOccGen_lastAdj_iff hk pat σ h.1.1).mpr ⟨⟨h.1.1, by simp, h.2⟩, h.1.2⟩⟩]
  refine sum_congr rfl fun pat _ => ?_
  unfold LehmerHomomesy.occGen
  congr!

open Classical in
lemma sum_end {m n : ℕ} (c : Equiv.Perm (Fin (m + 1)) → ℂ) (σ : Equiv.Perm (Fin n)) :
    ∑ pat, c pat * (occEnd pat σ : ℂ) = ∑ f : Fin (m + 1) → Fin n,
      if StrictMono f ∧ (f (Fin.last m) : ℕ) + 1 = n then c (ordOf fun i => σ (f i)) else 0 := by
  rw [← sum_occ c σ (fun pat f => LehmerHomomesy.isOccGen pat (fun _ => false) σ f ∧
    (f (Fin.last m) : ℕ) + 1 = n) (fun f => (f (Fin.last m) : ℕ) + 1 = n)
    fun pat f => ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.2⟩, fun h => ⟨⟨h.1.1, by simp, h.2⟩, h.1.2⟩⟩]
  refine sum_congr rfl fun pat _ => ?_
  unfold occEnd
  congr!

open Classical in
/-- Removing the words with a property from all increasing words. -/
lemma sum_compl {k n : ℕ} (F : (Fin k → Fin n) → ℂ) (Q : (Fin k → Fin n) → Prop)
    [DecidablePred Q] :
    (∑ f : Fin k → Fin n, if StrictMono f ∧ True then F f else 0) -
      (∑ f : Fin k → Fin n, if StrictMono f ∧ Q f then F f else 0) =
      ∑ f : Fin k → Fin n, if StrictMono f ∧ ¬Q f then F f else 0 := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases h1 : StrictMono f <;> by_cases h2 : Q f <;> simp [h1, h2]

lemma succAbove_X {m : ℕ} (a : Fin (m + 1)) :
    ((Fin.last m).castSucc.succAbove a : ℕ) = if (a : ℕ) < m then (a : ℕ) else a + 1 := by
  have ha := a.2
  by_cases h : (a : ℕ) < m
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]; rfl

/-- The next-to-last letter is ignored. -/
theorem count_delR {m n : ℕ} (hm : 1 ≤ m) (β : Equiv.Perm (Fin (m + 1)) → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ pat, β (delP (Fin.last m).castSucc pat) *
        (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj (m + 2)) σ : ℂ) =
      ∑ pat, β pat * (LehmerHomomesy.occClassical pat σ : ℂ) -
        ∑ pat, β pat * (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj (m + 1)) σ : ℂ) := by
  classical
  have hk : 2 ≤ m + 1 := by omega
  rw [sum_adj (by omega) (fun pat => β (delP (Fin.last m).castSucc pat)) σ, sum_class, sum_adj hk,
    sum_compl (fun f => β (ordOf fun i => σ (f i))), ← sum_filter, ← sum_filter]
  refine sum_bij (fun f _ => fun i => f ((Fin.last m).castSucc.succAbove i)) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨h1, h2⟩ := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _, h1.comp (Fin.strictMono_succAbove _), fun h3 => ?_⟩
    have h4 : (f ((Fin.last m).castSucc.succAbove ⟨m, by omega⟩) : ℕ) =
        f ((Fin.last m).castSucc.succAbove ⟨m - 1, by omega⟩) + 1 := h3
    have h5 : (f ⟨m + 1, by omega⟩ : ℕ) = f ⟨m, by omega⟩ + 1 := h2
    have e1 : (Fin.last m).castSucc.succAbove ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ :=
      Fin.ext (by rw [succAbove_X]; simp)
    have e2 : (Fin.last m).castSucc.succAbove ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ :=
      Fin.ext (by rw [succAbove_X, if_pos (by simp only; omega)])
    have h6 : (f ⟨m - 1, by omega⟩ : ℕ) < f ⟨m, by omega⟩ :=
      h1 (Fin.lt_def.mpr (by simp only; omega))
    rw [e1, e2] at h4
    omega
  · intro f hf g hg hfg
    have a1 : (f ⟨m + 1, by omega⟩ : ℕ) = f ⟨m, by omega⟩ + 1 := (mem_filter.mp hf).2.2
    have a2 : (g ⟨m + 1, by omega⟩ : ℕ) = g ⟨m, by omega⟩ + 1 := (mem_filter.mp hg).2.2
    have e : ∀ a, a ≠ (Fin.last m).castSucc → f a = g a := fun a ha => by
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      exact congrFun hfg b
    have e1 := e ⟨m + 1, by omega⟩ (by simp [Fin.ext_iff])
    funext a
    by_cases ha : a = (Fin.last m).castSucc
    · subst ha
      apply Fin.ext
      change (f ⟨m, _⟩ : ℕ) = g ⟨m, _⟩
      rw [e1] at a1
      omega
    · exact e a ha
  · intro f hf
    obtain ⟨h1, h2⟩ := (mem_filter.mp hf).2
    have hl : (f ⟨m - 1, by omega⟩ : ℕ) < f (Fin.last m) :=
      h1 (Fin.lt_def.mpr (by simp only [Fin.val_last]; omega))
    have h2' : (f (Fin.last m) : ℕ) ≠ f ⟨m - 1, by omega⟩ + 1 := h2
    let g : Fin (m + 2) → Fin n := fun a => if h : (a : ℕ) < m then f ⟨a, by omega⟩ else
      if (a : ℕ) = m then ⟨f (Fin.last m) - 1, by have := (f (Fin.last m)).2; omega⟩
      else f (Fin.last m)
    have hg : StrictMono g := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      have hi := i.2
      rw [Fin.lt_def]
      simp only [g, Fin.val_castSucc, Fin.val_succ]
      by_cases c1 : (i : ℕ) + 1 < m
      · rw [dif_pos (by omega), dif_pos c1]
        exact h1 (Fin.lt_def.mpr (by simp))
      · by_cases c2 : (i : ℕ) + 1 = m
        · rw [dif_pos (by omega), dif_neg c1, if_pos c2]
          have : (⟨i, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this]
          simp only
          omega
        · rw [dif_neg (by omega), if_pos (by omega), dif_neg (by omega), if_neg (by omega)]
          simp only
          omega
    refine ⟨g, mem_filter.mpr ⟨mem_univ _, hg, ?_⟩, ?_⟩
    · change (g ⟨m + 1, by omega⟩ : ℕ) = g ⟨m, by omega⟩ + 1
      simp only [g]
      rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos trivial]
      simp only
      omega
    · funext a
      have ha := a.2
      have h3 := succAbove_X a
      simp only [g]
      by_cases c1 : (a : ℕ) < m
      · rw [if_pos c1] at h3
        rw [dif_pos (by omega)]
        congr 1
        exact Fin.ext h3
      · rw [if_neg c1] at h3
        rw [dif_neg (by omega), if_neg (by omega)]
        congr 1
        exact Fin.ext (by simp only [Fin.val_last]; omega)
  · intro f hf
    exact congrArg β (delP_ordOf _ (σ.injective.comp (mem_filter.mp hf).2.1.injective))

/-- The last letter is ignored. -/
theorem count_delL {m n : ℕ} (β : Equiv.Perm (Fin (m + 1)) → ℂ) (σ : Equiv.Perm (Fin n)) :
    ∑ pat, β (delP (Fin.last (m + 1)) pat) *
        (LehmerHomomesy.occGen pat (LehmerAdj.lastAdj (m + 2)) σ : ℂ) =
      ∑ pat, β pat * (LehmerHomomesy.occClassical pat σ : ℂ) -
        ∑ pat, β pat * (occEnd pat σ : ℂ) := by
  classical
  rw [sum_adj (by omega) (fun pat => β (delP (Fin.last (m + 1)) pat)) σ, sum_class, sum_end,
    sum_compl (fun f => β (ordOf fun i => σ (f i))), ← sum_filter, ← sum_filter]
  refine sum_bij (fun f _ => fun i => f ((Fin.last (m + 1)).succAbove i)) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨h1, h2⟩ := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _, h1.comp (Fin.strictMono_succAbove _), fun h3 => ?_⟩
    rw [Fin.succAbove_last] at h3
    have h5 : (f ⟨m + 1, by omega⟩ : ℕ) = f ⟨m, by omega⟩ + 1 := h2
    have h6 := (f ⟨m + 1, by omega⟩).2
    have h4 : (f ⟨m, by omega⟩ : ℕ) + 1 = n := h3
    omega
  · intro f hf g hg hfg
    have a1 : (f (Fin.last (m + 1)) : ℕ) = f ⟨m, by omega⟩ + 1 := (mem_filter.mp hf).2.2
    have a2 : (g (Fin.last (m + 1)) : ℕ) = g ⟨m, by omega⟩ + 1 := (mem_filter.mp hg).2.2
    have e : ∀ a, a ≠ Fin.last (m + 1) → f a = g a := fun a ha => by
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      exact congrFun hfg b
    have e1 := e ⟨m, by omega⟩ (by simp [Fin.ext_iff])
    funext a
    by_cases ha : a = Fin.last (m + 1)
    · subst ha
      apply Fin.ext
      rw [a1, a2, e1]
    · exact e a ha
  · intro f hf
    obtain ⟨h1, h2⟩ := (mem_filter.mp hf).2
    have hl : (f (Fin.last m) : ℕ) + 1 < n := by have := (f (Fin.last m)).2; omega
    let g : Fin (m + 2) → Fin n := Fin.snoc (α := fun _ => Fin n) f ⟨f (Fin.last m) + 1, hl⟩
    refine ⟨g, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [g]
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.lt_def]
        simp
      · simp only [g]
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact h1 (Fin.castSucc_lt_succ)
    · change (g (Fin.last (m + 1)) : ℕ) = g (Fin.last m).castSucc + 1
      simp only [g]
      rw [Fin.snoc_last, Fin.snoc_castSucc]
    · funext a
      simp only [g]
      rw [Fin.succAbove_last, Fin.snoc_castSucc]
  · intro f hf
    exact congrArg β (delP_ordOf _ (σ.injective.comp (mem_filter.mp hf).2.1.injective))

/-- The weighted sum of the counts whose last letter is at the last place. -/
theorem sum_weight_end {m n : ℕ} (hn : 1 ≤ n) (W : ℕ → ℕ → ℂ) (c : Equiv.Perm (Fin (m + 1)) → ℂ) :
    ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ s : Slots n, weight W n s *
        ∑ pat, c pat * (occEnd pat (patOf n s) : ℂ) =
      W 1 0 * runB W (n - 1) n (ffamOf (m + 1) c) 1 ((0 : Fin 1), ()) 0 := by
  classical
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let p : (Fin (N + 1) → Bool) → Prop := fun B => ∀ q : Fin 1,
    B ⟨q.1 + (N + 1 - 1), by have := q.2; omega⟩ = (fun _ : Fin 1 => true) q
  have hp : ∀ B, p B ↔ B (Fin.last N) = true := fun B => by
    have e : ∀ q : Fin 1, (⟨q.1 + (N + 1 - 1), by have := q.2; omega⟩ : Fin (N + 1)) = Fin.last N :=
      fun q => Fin.ext (by have := q.2; simp only [Fin.val_last]; omega)
    simp only [p, e]
    exact ⟨fun h => h 0, fun h _ => h⟩
  have key : ∀ s : Slots (N + 1), ∑ pat, c pat * (occEnd pat (patOf (N + 1) s) : ℂ) =
      ∑ B : Fin (N + 1) → Bool, if p B then appF (ffamOf (m + 1) c) (mark (N + 1) s B) else 0 := by
    intro s
    rw [sum_end, ← sum_filter, ← sum_filter]
    have h1 : ∑ B with p B, appF (ffamOf (m + 1) c) (mark (N + 1) s B) =
        ∑ B with (p B ∧ (posSet B).card = m + 1), appF (ffamOf (m + 1) c) (mark (N + 1) s B) := by
      symm
      refine sum_subset (fun B hB => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2.1⟩)
        fun B hB hnot => ?_
      obtain ⟨hcard, _, _⟩ := mark_sem (N + 1) s B
      have hne : (mark (N + 1) s B).1 ≠ m + 1 := fun h =>
        hnot (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2, hcard.trans h⟩)
      simp [appF, ffamOf, hne]
    rw [h1]
    symm
    refine sum_bij (fun B hB => ((posSet B).orderEmbOfFin (mem_filter.mp hB).2.2 :
      Fin (m + 1) → Fin (N + 1))) ?_ ?_ ?_ ?_
    · intro B hB
      obtain ⟨h2, hcard⟩ := (mem_filter.mp hB).2
      refine mem_filter.mpr ⟨mem_univ _, ((posSet B).orderEmbOfFin hcard).strictMono, ?_⟩
      have h3 : Fin.last N ∈ Set.range ((posSet B).orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]
        simpa [posSet] using (hp B).mp h2
      obtain ⟨a, ha⟩ := h3
      have h4 := ((posSet B).orderEmbOfFin hcard).monotone (Fin.le_last a)
      rw [ha] at h4
      have h5 := Fin.le_def.mp h4
      have h6 := ((posSet B).orderEmbOfFin hcard (Fin.last m)).2
      simp only [Fin.val_last] at h5
      omega
    · intro B₁ hB₁ B₂ hB₂ heq
      have hP : posSet B₁ = posSet B₂ := by
        rw [← Finset.image_orderEmbOfFin_univ (posSet B₁) (mem_filter.mp hB₁).2.2,
          ← Finset.image_orderEmbOfFin_univ (posSet B₂) (mem_filter.mp hB₂).2.2, heq]
      funext x
      have hx : (B₁ x = true) ↔ (B₂ x = true) := by
        have := Finset.ext_iff.1 hP x
        simpa [posSet] using this
      cases h1 : B₁ x <;> cases h2 : B₂ x <;> simp_all
    · intro f hf
      obtain ⟨hmono, hl⟩ := (mem_filter.mp hf).2
      let B : Fin (N + 1) → Bool := fun x => decide (x ∈ univ.image f)
      have hPB : posSet B = univ.image f := by ext x; simp [posSet, B]
      have hcard : (posSet B).card = m + 1 := by
        rw [hPB, card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
      have hpB : p B := (hp B).mpr (by
        have : f (Fin.last m) = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
        simp only [B, decide_eq_true_eq]
        exact mem_image.mpr ⟨_, mem_univ _, this⟩)
      exact ⟨B, mem_filter.mpr ⟨mem_univ _, hpB, hcard⟩, (orderEmbOfFin_unique hcard
        (fun x => by rw [hPB]; exact mem_image_of_mem f (mem_univ x)) hmono).symm⟩
    · intro B hB
      have hcard := (mem_filter.mp hB).2.2
      obtain ⟨hcard', hpat, _⟩ := mark_sem (N + 1) s B
      have hj : (mark (N + 1) s B).1 = m + 1 := hcard'.symm.trans hcard
      have hocc := isOccGen_of_mark_sem s B (mark (N + 1) s B).2.1 hcard' hpat hj
      have e1 : appF (ffamOf (m + 1) c) (mark (N + 1) s B) =
          c (hj ▸ patOf (mark (N + 1) s B).1 (mark (N + 1) s B).2.1) := by
        simp [appF, ffamOf, hj]
      rw [e1]
      congr 1
      have hi : Function.Injective fun i =>
          patOf (N + 1) s ((posSet B).orderEmbOfFin hcard i) :=
        (patOf (N + 1) s).injective.comp ((posSet B).orderEmbOfFin hcard).injective
      exact perm_eq_of_lt_iff fun a b => by rw [ordOf_lt' hi, hocc.2.2 a b]
  simp only [key]
  have h0 := sum_prefix_mark_ge W (ffamOf (m + 1) c) 1 (N + 1) hn (fun _ => true)
  have h0' : ∑ s : Slots (N + 1), weight W (N + 1) s * (∑ B : Fin (N + 1) → Bool,
      if p B then appF (ffamOf (m + 1) c) (mark (N + 1) s B) else 0) =
      (((N + 1).factorial : ℕ) : ℂ) * ((Nat.factorial 1 : ℕ) : ℂ)⁻¹ * ∑ t : Slots 1, weight W 1 t *
        appF (runB W (N + 1 - 1) (N + 1) (ffamOf (m + 1) c)) (mark 1 t fun _ => true) := by
    exact h0
  rw [h0']
  have h1 : ∑ t : Slots 1, weight W 1 t * appF (runB W (N + 1 - 1) (N + 1) (ffamOf (m + 1) c))
      (mark 1 t fun _ => true) = W 1 0 *
        runB W (N + 1 - 1) (N + 1) (ffamOf (m + 1) c) 1 ((0 : Fin 1), ()) 0 := by
    let u : Slots 0 := ()
    have h2 : (univ : Finset (Slots 1)) = {mkSlot (0 : Fin 1) u} :=
      eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun b _ =>
        Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl⟩
    have h3 : weight W 1 (mkSlot (0 : Fin 1) u) = W 1 0 := by
      refine (weight_mkSlot W 0 (0 : Fin 1) u).trans ?_
      simp [weight]
    rw [h2, sum_singleton, h3]
    congr 1
    have h4 := mark_B1 0 0 u
    have h5 : (fun q : Fin (0 + 1) => decide (q.1 < 1)) = fun _ => true := by
      funext q; have := q.2; simp
    rw [h5] at h4
    refine (congrArg (appF _) h4).trans ?_
    change runB W (N + 1 - 1) (N + 1) (ffamOf (m + 1) c) 1 (0, ()) _ = _
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [h1]
  have hf : (((N + 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [Nat.factorial_one, Nat.cast_one, inv_one, mul_one, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]

end LehmerLim
