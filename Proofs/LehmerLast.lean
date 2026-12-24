import Proofs.LehmerSwap
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Ring

/-!
# Swap condition and splitting along the last two slots

A function on the words with `m + 2` letters that satisfies the swap condition and is the sum of a
multiple of the last descent, a function that ignores the next-to-last slot and a function that
ignores the last slot, is a linear combination of `1` and the Lehmer digits.

For a word `u` with `m + 1` letters let `del c i u` be the change of `c` when a new letter that is a
neighbour in value of the letter at slot `i` moves from below to above that letter. By the swap
condition this does not depend on the slot of the new letter. The main step shows that `del c i u`
does not depend on `u`.
-/

open Finset Equiv

namespace LehmerLast

/-! ### Words of integers -/

/-- The rank permutation (slot to rank) of a word. -/
def ordOf {n : ℕ} (w : Fin n → ℤ) : Perm (Fin n) := (Tuple.sort w)⁻¹

/-- Two words have the same relative order. -/
def Same {n : ℕ} (w w' : Fin n → ℤ) : Prop := ∀ a b, w a < w b ↔ w' a < w' b

lemma ordOf_lt {n : ℕ} {w : Fin n → ℤ} (hw : Function.Injective w) (a b : Fin n) :
    ordOf w a < ordOf w b ↔ w a < w b := by
  have hs : StrictMono (w ∘ Tuple.sort w) :=
    (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
  have := hs.lt_iff_lt (a := (Tuple.sort w)⁻¹ a) (b := (Tuple.sort w)⁻¹ b)
  simpa [ordOf] using this.symm

lemma perm_ext_lt {n : ℕ} {π π' : Perm (Fin n)} (h : ∀ a b, π a < π b ↔ π' a < π' b) :
    π = π' := by
  have hs : StrictMono (fun x => π (π'.symm x)) := fun x y hxy => (h _ _).2 (by simpa using hxy)
  have h1 : (fun x => π (π'.symm x)) = id := (hs.range_inj strictMono_id).1 (by
    rw [Set.range_id]
    exact (π'.symm.trans π).surjective.range_eq)
  ext a
  have := congrFun h1 (π' a)
  simpa using congrArg Fin.val this

lemma Same.inj {n : ℕ} {w w' : Fin n → ℤ} (h : Same w w') (hw : Function.Injective w) :
    Function.Injective w' := by
  intro a b hab
  have h1 := h a b
  have h2 := h b a
  apply hw
  omega

lemma ordOf_congr {n : ℕ} {w w' : Fin n → ℤ} (hw : Function.Injective w) (h : Same w w') :
    ordOf w = ordOf w' :=
  perm_ext_lt fun a b => by rw [ordOf_lt hw, ordOf_lt (h.inj hw), h a b]

lemma ordOf_comp {n : ℕ} {w : Fin n → ℤ} (hw : Function.Injective w) (σ : Perm (Fin n)) :
    ordOf (w ∘ σ) = ordOf w * σ :=
  perm_ext_lt fun a b => by
    rw [ordOf_lt (hw.comp σ.injective), Perm.mul_apply, Perm.mul_apply, ordOf_lt hw]
    rfl

/-- A permutation as a word. -/
def wd {n : ℕ} (π : Perm (Fin n)) : Fin n → ℤ := fun t => ((π t : ℕ) : ℤ)

lemma wd_inj {n : ℕ} (π : Perm (Fin n)) : Function.Injective (wd π) := by
  intro a b h
  apply π.injective
  apply Fin.ext
  simpa [wd] using h

lemma ordOf_wd {n : ℕ} (π : Perm (Fin n)) : ordOf (wd π) = π :=
  perm_ext_lt fun a b => by rw [ordOf_lt (wd_inj π)]; simp [wd]

lemma same_ordOf {n : ℕ} {w : Fin n → ℤ} (hw : Function.Injective w) : Same w (wd (ordOf w)) :=
  fun a b => by rw [← ordOf_lt hw]; simp [wd]

/-- Words that differ at one slot only, where the letters compare equally with all others. -/
lemma same_of_off {n : ℕ} {A B : Fin n → ℤ} (k : Fin n) (h : ∀ r, r ≠ k → A r = B r)
    (h1 : ∀ r, r ≠ k → (A k < A r ↔ B k < B r)) (h2 : ∀ r, r ≠ k → (A r < A k ↔ B r < B k)) :
    Same A B := by
  intro a b
  by_cases ha : a = k
  · by_cases hb : b = k
    · rw [ha, hb]; simp
    · rw [ha]; exact h1 b hb
  · by_cases hb : b = k
    · rw [hb]; exact h2 a ha
    · rw [h a ha, h b hb]

lemma same_two {n : ℕ} (u : Fin n → ℤ) : Same (fun t => 2 * u t) u := fun a b => by
  show 2 * u a < 2 * u b ↔ u a < u b
  omega

lemma two_inj {n : ℕ} {u : Fin n → ℤ} (hu : Function.Injective u) :
    Function.Injective (fun t => 2 * u t) := fun a b h => hu (by
  have : 2 * u a = 2 * u b := h
  omega)

variable {K : Type*} [Field K] {m : ℕ}

/-- The value of `c` at the order of a word. -/
def cv {n : ℕ} (c : Perm (Fin n) → K) (w : Fin n → ℤ) : K := c (ordOf w)

lemma cv_congr {n : ℕ} (c : Perm (Fin n) → K) {w w' : Fin n → ℤ} (hw : Function.Injective w)
    (h : Same w w') : cv c w = cv c w' := by unfold cv; rw [ordOf_congr hw h]

/-- Append the letter `v` to the word `u`. -/
def app {n : ℕ} (v : ℤ) (u : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  (Fin.last n).insertNth (α := fun _ => ℤ) v u

lemma app_last {n : ℕ} (v : ℤ) (u : Fin n → ℤ) : app v u (Fin.last n) = v := by
  unfold app; exact Fin.insertNth_apply_same _ _ _

lemma app_castSucc {n : ℕ} (v : ℤ) (u : Fin n → ℤ) (t : Fin n) : app v u t.castSucc = u t := by
  unfold app
  rw [← Fin.succAbove_last_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℤ) _ _ _ _

lemma app_inj {n : ℕ} {v : ℤ} {u : Fin n → ℤ} (hu : Function.Injective u) (hv : ∀ t, u t ≠ v) :
    Function.Injective (app v u) := by
  intro a b
  refine Fin.lastCases ?_ (fun s => ?_) a <;> refine Fin.lastCases ?_ (fun t => ?_) b
  · intro _; rfl
  · rw [app_last, app_castSucc]; intro h; exact absurd h.symm (hv t)
  · rw [app_last, app_castSucc]; intro h; exact absurd h (hv s)
  · rw [app_castSucc, app_castSucc]; intro h; rw [hu h]

/-- The change of `c` when a new letter crosses the letter at slot `i`. -/
def del (c : Perm (Fin (m + 2)) → K) (i : Fin (m + 1)) (u : Fin (m + 1) → ℤ) : K :=
  cv c (app (2 * u i - 1) fun t => 2 * u t) - cv c (app (2 * u i + 1) fun t => 2 * u t)

lemma app_odd_inj {n : ℕ} {u : Fin n → ℤ} (hu : Function.Injective u) (i : Fin n) (e : ℤ)
    (he : e = 1 ∨ e = -1) : Function.Injective (app (2 * u i + e) fun t => 2 * u t) :=
  app_inj (two_inj hu) fun t h => by
    have : 2 * u t = 2 * u i + e := h
    omega

lemma del_congr (c : Perm (Fin (m + 2)) → K) (i : Fin (m + 1)) {u u' : Fin (m + 1) → ℤ}
    (hu : Function.Injective u) (h : Same u u') : del c i u = del c i u' := by
  have key : ∀ e : ℤ, e = 1 ∨ e = -1 →
      cv c (app (2 * u i + e) fun t => 2 * u t) = cv c (app (2 * u' i + e) fun t => 2 * u' t) := by
    intro e he
    refine cv_congr c (app_odd_inj hu i e he) fun a b => ?_
    refine Fin.lastCases ?_ (fun s => ?_) a <;> refine Fin.lastCases ?_ (fun t => ?_) b <;>
      simp only [app_last, app_castSucc]
    · simp
    · have h1 := h i t; have h2 := h t i
      rcases he with rfl | rfl <;> constructor <;> intro h3 <;> by_contra h4 <;> omega
    · have h1 := h i s; have h2 := h s i
      rcases he with rfl | rfl <;> constructor <;> intro h3 <;> by_contra h4 <;> omega
    · have h1 := h s t
      constructor <;> intro h3 <;> by_contra h4 <;> omega
  unfold del
  rw [key 1 (Or.inl rfl), sub_eq_add_neg (2 * u i), sub_eq_add_neg (2 * u' i), key (-1) (Or.inr rfl)]

/-! ### The swap condition for words -/

lemma move_self (s s' : Fin (m + 2)) : LehmerSwap.move s s' s' = s := by
  simp [LehmerSwap.move]

lemma move_succAbove (s s' : Fin (m + 2)) (t : Fin (m + 1)) :
    LehmerSwap.move s s' (s'.succAbove t) = s.succAbove t := by
  simp [LehmerSwap.move]

lemma swapCond_word {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c)
    {w : Fin (m + 2) → ℤ} (hw : Function.Injective w) {i s s' : Fin (m + 2)} (h : i < s)
    (h' : i < s') (hlt : w s < w i) (hb : ∀ t, ¬ (w s < w t ∧ w t < w i)) :
    cv c w - cv c (w ∘ swap i s) =
      cv c (w ∘ LehmerSwap.move s s') - cv c ((w ∘ swap i s) ∘ LehmerSwap.move s s') := by
  have hadj : ((ordOf w i : Fin (m + 2)) : ℕ) = ordOf w s + 1 := by
    have h1 := (ordOf_lt hw s i).2 hlt
    by_contra h2
    have h3 : (ordOf w s : ℕ) + 1 < ordOf w i := by
      have : (ordOf w s : ℕ) < ordOf w i := h1
      omega
    have h4 := (ordOf w i).2
    obtain ⟨t, ht⟩ := (ordOf w).surjective ⟨(ordOf w s : ℕ) + 1, by omega⟩
    refine hb t ⟨(ordOf_lt hw s t).1 ?_, (ordOf_lt hw t i).1 ?_⟩
    · rw [ht, Fin.lt_def]; simp
    · rw [ht, Fin.lt_def]; exact h3
  have key := hS (ordOf w) i s s' h h' hadj
  have hw2 : Function.Injective (w ∘ swap i s) := hw.comp (swap i s).injective
  unfold cv
  rw [ordOf_comp hw, ordOf_comp hw, ordOf_comp hw2, ordOf_comp hw, mul_swap_eq_swap_mul, mul_assoc]
  exact key

/-- The change of `c` under the swap of two letters that are neighbours in value. -/
theorem step {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c)
    {w : Fin (m + 2) → ℤ} (hw : Function.Injective w) {i : Fin (m + 1)} {s : Fin (m + 2)}
    (h : i.castSucc < s) (hlt : w s < w i.castSucc)
    (hb : ∀ t, ¬ (w s < w t ∧ w t < w i.castSucc)) :
    cv c w - cv c (w ∘ swap i.castSucc s) = del c i (w ∘ s.succAbove) := by
  have hi : s.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ h
  have hne : ∀ t, w (s.succAbove t) ≠ w s := fun t h1 => Fin.succAbove_ne s t (hw h1)
  have hni : ∀ t, t ≠ i → w (s.succAbove t) ≠ w i.castSucc := fun t ht h1 =>
    ht (Fin.succAbove_right_injective (p := s) (by rw [hw h1, hi]))
  have hsw : ∀ t, t ≠ i → swap i.castSucc s (s.succAbove t) = s.succAbove t := fun t ht =>
    swap_apply_of_ne_of_ne (fun h1 => ht (Fin.succAbove_right_injective (p := s) (by rw [h1, hi])))
      (Fin.succAbove_ne s t)
  rw [swapCond_word hS hw h (Fin.castSucc_lt_last i) hlt hb]
  have L : ∀ t : Fin (m + 1), LehmerSwap.move s (Fin.last (m + 1)) t.castSucc = s.succAbove t := by
    intro t; rw [← Fin.succAbove_last_apply]; exact move_succAbove _ _ _
  have L0 : LehmerSwap.move s (Fin.last (m + 1)) (Fin.last (m + 1)) = s := move_self _ _
  unfold del
  congr 1
  · refine cv_congr c (hw.comp (LehmerSwap.move _ _).injective) fun a b => ?_
    refine Fin.lastCases ?_ (fun p => ?_) a <;> refine Fin.lastCases ?_ (fun q => ?_) b <;>
      simp only [app_last, app_castSucc, Function.comp_apply, L, L0, hi]
    · simp
    · have h1 := hb (s.succAbove q); have h2 := hne q
      constructor <;> intro h3 <;> by_contra h4 <;> omega
    · have h1 := hb (s.succAbove p); have h2 := hne p
      constructor <;> intro h3 <;> by_contra h4 <;> omega
    · constructor <;> intro h3 <;> omega
  · refine cv_congr c ((hw.comp (swap _ _).injective).comp (LehmerSwap.move _ _).injective)
      fun a b => ?_
    have V : ∀ t, w (swap i.castSucc s (s.succAbove t)) =
        if t = i then w s else w (s.succAbove t) := by
      intro t
      split_ifs with ht
      · rw [ht, hi, swap_apply_left]
      · rw [hsw t ht]
    refine Fin.lastCases ?_ (fun p => ?_) a <;> refine Fin.lastCases ?_ (fun q => ?_) b <;>
      simp only [app_last, app_castSucc, Function.comp_apply, L, L0, hi, V, swap_apply_right]
    · simp
    · split_ifs with hq
      · rw [hq, hi]; constructor <;> intro h3 <;> omega
      · have h1 := hb (s.succAbove q); have h2 := hni q hq
        constructor <;> intro h3 <;> by_contra h4 <;> omega
    · split_ifs with hp
      · rw [hp, hi]; constructor <;> intro h3 <;> omega
      · have h1 := hb (s.succAbove p); have h2 := hni p hp
        constructor <;> intro h3 <;> by_contra h4 <;> omega
    · split_ifs with hp hq hq
      · rw [hp, hq]; simp
      · rw [hp, hi]
        have h1 := hb (s.succAbove q); have h2 := hni q hq; have h5 := hne q
        constructor <;> intro h3 <;> by_contra h4 <;> omega
      · rw [hq, hi]
        have h1 := hb (s.succAbove p); have h2 := hni p hp; have h5 := hne p
        constructor <;> intro h3 <;> by_contra h4 <;> omega
      · constructor <;> intro h3 <;> omega

/-! ### Splitting along the last two slots -/

/-- Same relative order on all slots other than `s`. -/
def AgreeOff (s : Fin (m + 2)) (π π' : Perm (Fin (m + 2))) : Prop :=
  ∀ a b, a ≠ s → b ≠ s → (π a < π b ↔ π' a < π' b)

/-- `c` is the last descent times a function `l` that ignores the last slot, plus functions that
ignore one of the last two slots. -/
def Split (c : Perm (Fin (m + 2)) → K) : Prop :=
  ∃ l f g : Perm (Fin (m + 2)) → K,
    (∀ π π', AgreeOff (Fin.last (m + 1)) π π' → l π = l π') ∧
    (∀ π π', AgreeOff (Fin.castSucc (Fin.last m)) π π' → f π = f π') ∧
    (∀ π π', AgreeOff (Fin.last (m + 1)) π π' → g π = g π') ∧
    ∀ π, c π =
      (if π (Fin.last (m + 1)) < π (Fin.castSucc (Fin.last m)) then l π else 0) + f π + g π

/-- The change at a slot that is not the last one does not depend on the last letter. -/
theorem del_last {c : Perm (Fin (m + 2)) → K} (hD : Split c) {i : Fin (m + 1)}
    (hi : i ≠ Fin.last m) {u u' : Fin (m + 1) → ℤ} (hu : Function.Injective u)
    (hu' : Function.Injective u')
    (h : ∀ a b, a ≠ Fin.last m → b ≠ Fin.last m → (u a < u b ↔ u' a < u' b)) :
    del c i u = del c i u' := by
  obtain ⟨l, f, g, hl', hf, hg, hc⟩ := hD
  have J : ∀ {u : Fin (m + 1) → ℤ}, Function.Injective u → ∀ e : ℤ, e = 1 ∨ e = -1 →
      Function.Injective (app (2 * u i + e) fun t => 2 * u t) := fun hu e he => app_odd_inj hu i e he
  -- within one word: the descent term and `g` do not change
  have one : ∀ {u : Fin (m + 1) → ℤ}, Function.Injective u → del c i u =
      f (ordOf (app (2 * u i + -1) fun t => 2 * u t)) -
        f (ordOf (app (2 * u i + 1) fun t => 2 * u t)) := by
    intro u hu
    have h1 := J hu 1 (Or.inl rfl)
    have h2 := J hu (-1) (Or.inr rfl)
    have hl : u i ≠ u (Fin.last m) := fun h3 => hi (hu h3)
    have hag : AgreeOff (Fin.last (m + 1)) (ordOf (app (2 * u i + -1) fun t => 2 * u t))
        (ordOf (app (2 * u i + 1) fun t => 2 * u t)) := by
      intro a b ha hb
      obtain ⟨p, rfl⟩ := Fin.exists_castSucc_eq.2 ha
      obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      rw [ordOf_lt h2, ordOf_lt h1]
      simp only [app_castSucc]
    have hif : (ordOf (app (2 * u i + -1) fun t => 2 * u t) (Fin.last (m + 1)) <
          ordOf (app (2 * u i + -1) fun t => 2 * u t) (Fin.last m).castSucc) ↔
        (ordOf (app (2 * u i + 1) fun t => 2 * u t) (Fin.last (m + 1)) <
          ordOf (app (2 * u i + 1) fun t => 2 * u t) (Fin.last m).castSucc) := by
      rw [ordOf_lt h2, ordOf_lt h1]
      simp only [app_castSucc, app_last]
      constructor <;> intro h3 <;> omega
    unfold del cv
    rw [sub_eq_add_neg (2 * u i) 1, hc, hc (ordOf (app (2 * u i + 1) fun t => 2 * u t)),
      hg _ _ hag, hl' _ _ hag, if_congr hif rfl rfl]
    ring
  have two : ∀ e : ℤ, e = 1 ∨ e = -1 → f (ordOf (app (2 * u i + e) fun t => 2 * u t)) =
      f (ordOf (app (2 * u' i + e) fun t => 2 * u' t)) := by
    intro e he
    refine hf _ _ ?_
    have hne : ∀ p : Fin (m + 1), p.castSucc ≠ (Fin.last m).castSucc → p ≠ Fin.last m :=
      fun p hp h1 => hp (by rw [h1])
    intro a b
    refine Fin.lastCases ?_ (fun s => ?_) a <;> refine Fin.lastCases ?_ (fun t => ?_) b <;>
      intro ha hb <;> rw [ordOf_lt (J hu e he), ordOf_lt (J hu' e he)] <;>
      simp only [app_last, app_castSucc]
    · simp
    · have h1 := h i t hi (hne t hb); have h2 := h t i (hne t hb) hi
      rcases he with rfl | rfl <;> constructor <;> intro h3 <;> by_contra h4 <;> omega
    · have h1 := h i s hi (hne s ha); have h2 := h s i (hne s ha) hi
      rcases he with rfl | rfl <;> constructor <;> intro h3 <;> by_contra h4 <;> omega
    · have h1 := h s t (hne s ha) (hne t hb)
      constructor <;> intro h3 <;> by_contra h4 <;> omega
  rw [one hu, one hu', two 1 (Or.inl rfl), two (-1) (Or.inr rfl)]

/-! ### Swaps that do not involve the slot -/

lemma app_comp_swap {n : ℕ} (v : ℤ) (u : Fin n → ℤ) (p q : Fin n) :
    app v u ∘ swap p.castSucc q.castSucc = app v (u ∘ swap p q) := by
  funext a
  refine Fin.lastCases ?_ (fun t => ?_) a
  · rw [Function.comp_apply, swap_apply_of_ne_of_ne (Fin.castSucc_lt_last p).ne'
      (Fin.castSucc_lt_last q).ne', app_last, app_last]
  · rw [Function.comp_apply, (Fin.castSucc_injective n).swap_apply, app_castSucc, app_castSucc]
    rfl

theorem del_swap_off {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c) (hD : Split c)
    {u : Fin (m + 1) → ℤ} (hu : Function.Injective u) {i p q : Fin (m + 1)} (hpq : p < q)
    (hp : i ≠ p) (hq : i ≠ q) (hlt : u q < u p) (hb : ∀ t, ¬ (u q < u t ∧ u t < u p)) :
    del c i u = del c i (u ∘ swap p q) := by
  have hup : u i ≠ u p := fun h => hp (hu h)
  have huq : u i ≠ u q := fun h => hq (hu h)
  have key : ∀ e : ℤ, e = 1 ∨ e = -1 →
      cv c (app (2 * u i + e) fun t => 2 * u t) -
        cv c (app (2 * u i + e) fun t => 2 * (u ∘ swap p q) t) =
      del c p ((app (2 * u i + e) fun t => 2 * u t) ∘ q.castSucc.succAbove) := by
    intro e he
    rw [← step hS (app_odd_inj hu i e he) (i := p) (s := q.castSucc) (by simpa using hpq)
      (by simp only [app_castSucc]; omega) ?_, app_comp_swap]
    · rfl
    · intro t
      refine Fin.lastCases ?_ (fun r => ?_) t <;> simp only [app_last, app_castSucc]
      · have := hb i
        rcases he with rfl | rfl <;> omega
      · have := hb r
        omega
  have hX : del c p ((app (2 * u i + 1) fun t => 2 * u t) ∘ q.castSucc.succAbove) =
      del c p ((app (2 * u i + -1) fun t => 2 * u t) ∘ q.castSucc.succAbove) := by
    have hne : ∀ t : Fin (m + 1), t ≠ Fin.last m → ∀ e : ℤ,
        app (2 * u i + e) (fun t => 2 * u t) (q.castSucc.succAbove t) =
          app (2 * u i + 1) (fun t => 2 * u t) (q.castSucc.succAbove t) := by
      intro t ht e
      have h1 : q.castSucc.succAbove t ≠ Fin.last (m + 1) := by
        intro h2
        apply ht
        have h3 := congrArg Fin.val h2
        have h4 := t.2
        have h5 := q.2
        apply Fin.ext
        simp only [Fin.succAbove, Fin.val_last] at h3 ⊢
        split_ifs at h3 with h6
        · simp at h3; omega
        · simp at h3; omega
      obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.2 h1
      rw [← hr, app_castSucc, app_castSucc]
    refine del_last hD (hpq.trans_le (Fin.le_last q)).ne
      ((app_odd_inj hu i 1 (Or.inl rfl)).comp Fin.succAbove_right_injective)
      ((app_odd_inj hu i (-1) (Or.inr rfl)).comp Fin.succAbove_right_injective) fun a b ha hb => ?_
    simp only [Function.comp_apply]
    rw [hne a ha (-1), hne b hb (-1)]
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  have h3 : (u ∘ swap p q) i = u i := by
    rw [Function.comp_apply, swap_apply_of_ne_of_ne hp hq]
  unfold del
  rw [h3, sub_eq_add_neg (2 * u i) 1]
  rw [hX] at h1
  linear_combination h2 - h1

/-! ### Three letters with consecutive values -/

/-- The six orders of the letters at the slots `i < q < t`; `v` is the word without the letter at
`q`, and `u` is the word without the letter at `t`. -/
theorem hexagon {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c)
    {z : Fin (m + 2) → ℤ} (hz : Function.Injective z) {i q t : Fin (m + 1)} (hiq : i < q)
    (hqt : q ≤ t) (h1 : z t.succ < z q.castSucc) (h2 : z q.castSucc < z i.castSucc)
    (b1 : ∀ r, ¬ (z t.succ < z r ∧ z r < z q.castSucc))
    (b2 : ∀ r, ¬ (z q.castSucc < z r ∧ z r < z i.castSucc)) :
    del c i ((z ∘ t.succ.succAbove) ∘ swap i q) + del c q ((z ∘ t.succ.succAbove) ∘ swap i q) +
        del c i (z ∘ q.castSucc.succAbove) =
      del c i (z ∘ t.succ.succAbove) + del c q (z ∘ t.succ.succAbove) +
        del c i ((z ∘ q.castSucc.succAbove) ∘ swap i t) := by
  have cqt : q.castSucc < t.succ := by rw [Fin.lt_def]; simp; omega
  have ciq : i.castSucc < q.castSucc := by simpa using hiq
  have cit : i.castSucc < t.succ := ciq.trans cqt
  have niq := ciq.ne
  have nqt := cqt.ne
  have nit := cit.ne
  have ti : t.succ.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ cit
  have tq : t.succ.succAbove q = q.castSucc := Fin.succAbove_of_castSucc_lt _ _ cqt
  have qi : q.castSucc.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ ciq
  have qt : q.castSucc.succAbove t = t.succ :=
    Fin.succAbove_of_le_castSucc _ _ (by simpa using hqt)
  have tinj := Fin.succAbove_right_injective (p := t.succ)
  have qinj := Fin.succAbove_right_injective (p := q.castSucc)
  have cmp : ∀ r, r ≠ t.succ → r ≠ q.castSucc →
      ((z t.succ < z r ↔ z q.castSucc < z r) ∧ (z r < z t.succ ↔ z r < z q.castSucc)) := by
    intro r hr1 hr2
    have a1 : z r ≠ z t.succ := fun h => hr1 (hz h)
    have a2 : z r ≠ z q.castSucc := fun h => hr2 (hz h)
    have a3 := b1 r
    omega
  have inj1 : ∀ x y, Function.Injective (z ∘ swap x y) := fun x y => hz.comp (swap x y).injective
  have inj2 : ∀ x y x' y', Function.Injective ((z ∘ swap x y) ∘ swap x' y') := fun x y x' y' =>
    (inj1 x y).comp (swap x' y').injective
  -- values after the swaps
  have s1 : swap i.castSucc q.castSucc t.succ = t.succ :=
    swap_apply_of_ne_of_ne nit.symm nqt.symm
  have s2 : swap i.castSucc t.succ q.castSucc = q.castSucc :=
    swap_apply_of_ne_of_ne niq.symm nqt
  have s3 : swap q.castSucc t.succ i.castSucc = i.castSucc := swap_apply_of_ne_of_ne niq nit
  have P1 := step hS hz (i := i) (s := q.castSucc) ciq h2 b2
  have P2 := step hS (inj1 i.castSucc q.castSucc) (i := i) (s := t.succ) cit
    (by simp only [Function.comp_apply, s1, swap_apply_left]; exact h1)
    (by intro r; simp only [Function.comp_apply, s1, swap_apply_left]; exact b1 _)
  have P3 := step hS (inj2 i.castSucc q.castSucc i.castSucc t.succ) (i := q) (s := t.succ) cqt
    (by simp only [Function.comp_apply, s2, swap_apply_left, swap_apply_right]; exact h2)
    (by intro r; simp only [Function.comp_apply, s2, swap_apply_left, swap_apply_right]; exact b2 _)
  have P4 := step hS hz (i := q) (s := t.succ) cqt h1 b1
  have P5 := step hS (inj1 q.castSucc t.succ) (i := i) (s := t.succ) cit
    (by simp only [Function.comp_apply, s3, swap_apply_right]; exact h2)
    (by intro r; simp only [Function.comp_apply, s3, swap_apply_right]; exact b2 _)
  have P6 := step hS (inj2 q.castSucc t.succ i.castSucc t.succ) (i := i) (s := q.castSucc) ciq
    (by simp only [Function.comp_apply, s2, swap_apply_left, swap_apply_right]; exact h1)
    (by intro r; simp only [Function.comp_apply, s2, swap_apply_left, swap_apply_right]; exact b1 _)
  have E : ((z ∘ swap i.castSucc q.castSucc) ∘ swap i.castSucc t.succ) ∘ swap q.castSucc t.succ =
      ((z ∘ swap q.castSucc t.succ) ∘ swap i.castSucc t.succ) ∘ swap i.castSucc q.castSucc := by
    funext r
    simp only [Function.comp_apply]
    congr 1
    by_cases ri : r = i.castSucc
    · subst ri; rw [s3, swap_apply_left, s1, swap_apply_left, s2, swap_apply_left]
    by_cases rq : r = q.castSucc
    · subst rq; rw [swap_apply_left, swap_apply_right, swap_apply_left, swap_apply_right,
        swap_apply_left, swap_apply_right]
    by_cases rt : r = t.succ
    · subst rt; rw [swap_apply_right, s2, swap_apply_right, s1, swap_apply_right, s3]
    · simp only [swap_apply_of_ne_of_ne ri rq, swap_apply_of_ne_of_ne ri rt,
        swap_apply_of_ne_of_ne rq rt]
  -- the words without one letter
  have W2 : (z ∘ swap i.castSucc q.castSucc) ∘ t.succ.succAbove =
      (z ∘ t.succ.succAbove) ∘ swap i q := by
    funext r
    simp only [Function.comp_apply]
    rw [← ti, ← tq, tinj.swap_apply]
  have W3 : del c q (((z ∘ swap i.castSucc q.castSucc) ∘ swap i.castSucc t.succ) ∘
      t.succ.succAbove) = del c q ((z ∘ t.succ.succAbove) ∘ swap i q) := by
    refine del_congr c q ((inj2 _ _ _ _).comp tinj) ?_
    have off : ∀ r, r ≠ i → ((z ∘ swap i.castSucc q.castSucc) ∘ swap i.castSucc t.succ)
        (t.succ.succAbove r) = z (t.succ.succAbove (swap i q r)) := by
      intro r hr
      have a1 : t.succ.succAbove r ≠ i.castSucc := fun h => hr (tinj (by rw [h, ti]))
      simp only [Function.comp_apply]
      rw [swap_apply_of_ne_of_ne a1 (Fin.succAbove_ne _ _)]
      rw [← ti, ← tq, tinj.swap_apply]
    have at0 : ((z ∘ swap i.castSucc q.castSucc) ∘ swap i.castSucc t.succ)
        (t.succ.succAbove i) = z t.succ := by
      simp only [Function.comp_apply]; rw [ti, swap_apply_left, s1]
    have at1 : z (t.succ.succAbove (swap i q i)) = z q.castSucc := by rw [swap_apply_left, tq]
    have ne : ∀ r, r ≠ i → t.succ.succAbove (swap i q r) ≠ q.castSucc := by
      intro r hr h
      apply hr
      exact (swap i q).injective ((tinj (h.trans tq.symm)).trans (swap_apply_left i q).symm)
    refine same_of_off i (fun r hr => off r hr) (fun r hr => ?_) (fun r hr => ?_)
    · show _ < ((z ∘ swap i.castSucc q.castSucc) ∘ swap i.castSucc t.succ) (t.succ.succAbove r) ↔
        z (t.succ.succAbove (swap i q i)) < z (t.succ.succAbove (swap i q r))
      rw [off r hr, at1]
      show ((z ∘ swap i.castSucc q.castSucc) ∘ swap i.castSucc t.succ) (t.succ.succAbove i) < _ ↔ _
      rw [at0]
      exact (cmp _ (Fin.succAbove_ne _ _) (ne r hr)).1
    · show ((z ∘ swap i.castSucc q.castSucc) ∘ swap i.castSucc t.succ) (t.succ.succAbove r) <
        ((z ∘ swap i.castSucc q.castSucc) ∘ swap i.castSucc t.succ) (t.succ.succAbove i) ↔
        z (t.succ.succAbove (swap i q r)) < z (t.succ.succAbove (swap i q i))
      rw [off r hr, at1, at0]
      exact (cmp _ (Fin.succAbove_ne _ _) (ne r hr)).2
  have W5 : del c i ((z ∘ swap q.castSucc t.succ) ∘ t.succ.succAbove) =
      del c i (z ∘ t.succ.succAbove) := by
    refine del_congr c i ((inj1 _ _).comp tinj) ?_
    have ne : ∀ r, r ≠ q → t.succ.succAbove r ≠ q.castSucc := fun r hr h => hr (tinj (by rw [h, tq]))
    have off : ∀ r, r ≠ q → (z ∘ swap q.castSucc t.succ) (t.succ.succAbove r) =
        z (t.succ.succAbove r) := by
      intro r hr
      rw [Function.comp_apply, swap_apply_of_ne_of_ne (ne r hr) (Fin.succAbove_ne _ _)]
    have at0 : (z ∘ swap q.castSucc t.succ) (t.succ.succAbove q) = z t.succ := by
      rw [Function.comp_apply, tq, swap_apply_left]
    refine same_of_off q (fun r hr => off r hr) (fun r hr => ?_) (fun r hr => ?_)
    · show (z ∘ swap q.castSucc t.succ) (t.succ.succAbove q) <
        (z ∘ swap q.castSucc t.succ) (t.succ.succAbove r) ↔
        z (t.succ.succAbove q) < z (t.succ.succAbove r)
      rw [off r hr, at0, tq]
      exact (cmp _ (Fin.succAbove_ne _ _) (ne r hr)).1
    · show (z ∘ swap q.castSucc t.succ) (t.succ.succAbove r) <
        (z ∘ swap q.castSucc t.succ) (t.succ.succAbove q) ↔
        z (t.succ.succAbove r) < z (t.succ.succAbove q)
      rw [off r hr, at0, tq]
      exact (cmp _ (Fin.succAbove_ne _ _) (ne r hr)).2
  have W6 : del c i ((z ∘ q.castSucc.succAbove) ∘ swap i t) =
      del c i (((z ∘ swap q.castSucc t.succ) ∘ swap i.castSucc t.succ) ∘ q.castSucc.succAbove) := by
    refine del_congr c i ((hz.comp qinj).comp (swap i t).injective) ?_
    have ne : ∀ r, r ≠ i → q.castSucc.succAbove (swap i t r) ≠ t.succ := by
      intro r hr h
      apply hr
      exact (swap i t).injective ((qinj (h.trans qt.symm)).trans (swap_apply_left i t).symm)
    have off : ∀ r, r ≠ i → z (q.castSucc.succAbove (swap i t r)) =
        ((z ∘ swap q.castSucc t.succ) ∘ swap i.castSucc t.succ) (q.castSucc.succAbove r) := by
      intro r hr
      simp only [Function.comp_apply]
      have e1 : swap i.castSucc t.succ (q.castSucc.succAbove r) =
          q.castSucc.succAbove (swap i t r) := by rw [← qi, ← qt, qinj.swap_apply]
      rw [e1, swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _) (ne r hr)]
    have at0 : ((z ∘ swap q.castSucc t.succ) ∘ swap i.castSucc t.succ)
        (q.castSucc.succAbove i) = z q.castSucc := by
      simp only [Function.comp_apply]; rw [qi, swap_apply_left, swap_apply_right]
    have at1 : z (q.castSucc.succAbove (swap i t i)) = z t.succ := by rw [swap_apply_left, qt]
    refine same_of_off i (fun r hr => off r hr) (fun r hr => ?_) (fun r hr => ?_)
    · show z (q.castSucc.succAbove (swap i t i)) < z (q.castSucc.succAbove (swap i t r)) ↔
        ((z ∘ swap q.castSucc t.succ) ∘ swap i.castSucc t.succ) (q.castSucc.succAbove i) <
        ((z ∘ swap q.castSucc t.succ) ∘ swap i.castSucc t.succ) (q.castSucc.succAbove r)
      rw [← off r hr, at0, at1]
      exact (cmp _ (ne r hr) (Fin.succAbove_ne _ _)).1
    · show z (q.castSucc.succAbove (swap i t r)) < z (q.castSucc.succAbove (swap i t i)) ↔
        ((z ∘ swap q.castSucc t.succ) ∘ swap i.castSucc t.succ) (q.castSucc.succAbove r) <
        ((z ∘ swap q.castSucc t.succ) ∘ swap i.castSucc t.succ) (q.castSucc.succAbove i)
      rw [← off r hr, at0, at1]
      exact (cmp _ (ne r hr) (Fin.succAbove_ne _ _)).2
  rw [E] at P3
  rw [W2] at P2
  rw [W3] at P3
  rw [W5] at P5
  rw [← W6] at P6
  linear_combination P4 + P5 + P6 - P1 - P2 - P3

/-- The relation for two letters `i < q` of a word. -/
theorem star {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c) (hD : Split c)
    {u : Fin (m + 1) → ℤ} (hu : Function.Injective u) {i q : Fin (m + 1)} (hiq : i < q)
    (hlt : u q < u i) (hb : ∀ t, ¬ (u q < u t ∧ u t < u i)) :
    del c i (u ∘ swap i q) + del c q (u ∘ swap i q) = del c i u + del c q u := by
  set z : Fin (m + 2) → ℤ := app (2 * u q + -1) fun t => 2 * u t with hzdef
  have hz : Function.Injective z := app_odd_inj hu q (-1) (Or.inr rfl)
  have zl : z (Fin.last m).succ = 2 * u q + -1 := by rw [Fin.succ_last, hzdef, app_last]
  have zc : ∀ t : Fin (m + 1), z t.castSucc = 2 * u t := fun t => by rw [hzdef, app_castSucc]
  have hall : ∀ P : ℤ → Prop, P (2 * u q + -1) → (∀ t, P (2 * u t)) → ∀ r, P (z r) := by
    intro P h0 h1 r
    refine Fin.lastCases ?_ (fun t => ?_) r
    · rw [← Fin.succ_last, zl]; exact h0
    · rw [zc]; exact h1 t
  have H := hexagon hS hz hiq (Fin.le_last q) (by rw [zl, zc]; omega) (by rw [zc, zc]; omega)
    (by rw [zl, zc]; exact hall (fun v => ¬ (_ ∧ v < _)) (by omega) fun t => by omega)
    (by rw [zc, zc]; exact hall (fun v => ¬ (_ ∧ v < _)) (by omega) fun t => by
          have := hb t; omega)
  have U : z ∘ (Fin.last m).succ.succAbove = fun t => 2 * u t := by
    funext t
    rw [Function.comp_apply, Fin.succ_last, Fin.succAbove_last_apply, zc]
  have il : i ≠ Fin.last m := (hiq.trans_le (Fin.le_last q)).ne
  have X : del c i (z ∘ q.castSucc.succAbove) =
      del c i ((z ∘ q.castSucc.succAbove) ∘ swap i (Fin.last m)) := by
    have qinj := Fin.succAbove_right_injective (p := q.castSucc)
    have ciq : i.castSucc < q.castSucc := by simpa using hiq
    have qi : q.castSucc.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ ciq
    have ql : q.castSucc.succAbove (Fin.last m) = (Fin.last m).succ :=
      Fin.succAbove_of_le_castSucc _ _ (by simpa using Fin.le_last q)
    refine del_last hD il (hz.comp qinj) ((hz.comp qinj).comp (swap _ _).injective)
      fun a b ha hb' => ?_
    -- letters other than those at `i`, `q` and the last slot
    have cmp : ∀ r, r ≠ i → r ≠ Fin.last m →
        ((z i.castSucc < z (q.castSucc.succAbove r) ↔
          z (Fin.last m).succ < z (q.castSucc.succAbove r)) ∧
        (z (q.castSucc.succAbove r) < z i.castSucc ↔
          z (q.castSucc.succAbove r) < z (Fin.last m).succ)) := by
      intro r hr hrl
      have a1 : q.castSucc.succAbove r ≠ Fin.last (m + 1) := by
        rw [← Fin.succ_last, ← ql]; exact fun h => hrl (qinj h)
      obtain ⟨s, hs⟩ := Fin.exists_castSucc_eq.2 a1
      have a2 : s ≠ q := by
        rintro rfl
        exact Fin.succAbove_ne _ _ hs.symm
      have a3 : s ≠ i := by
        rintro rfl
        exact hr (qinj (by rw [← hs, qi]))
      have a4 : u s ≠ u q := fun h => a2 (hu h)
      have a5 : u s ≠ u i := fun h => a3 (hu h)
      have a6 := hb s
      rw [← hs, zc, zc, zl]
      constructor <;> constructor <;> intro h <;> omega
    simp only [Function.comp_apply]
    by_cases hai : a = i
    · by_cases hbi : b = i
      · rw [hai, hbi]; simp
      · rw [hai, swap_apply_left, swap_apply_of_ne_of_ne hbi hb', ql, qi]
        exact (cmp b hbi hb').1
    · by_cases hbi : b = i
      · rw [hbi, swap_apply_left, swap_apply_of_ne_of_ne hai ha, ql, qi]
        exact (cmp a hai ha).2
      · rw [swap_apply_of_ne_of_ne hai ha, swap_apply_of_ne_of_ne hbi hb']
  rw [U, ← X] at H
  have e1 : ∀ j, del c j (fun t => 2 * u t) = del c j u := fun j =>
    del_congr c j (two_inj hu) (same_two u)
  have e2 : ∀ j, del c j ((fun t => 2 * u t) ∘ swap i q) = del c j (u ∘ swap i q) := fun j =>
    del_congr c j ((two_inj hu).comp (swap i q).injective) (same_two (u ∘ swap i q))
  rw [e1, e1, e2, e2] at H
  linear_combination H

/-- The change at a slot does not depend on whether a neighbour in value to its right is above or
below. -/
theorem del_cross {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c) (hD : Split c)
    {u : Fin (m + 1) → ℤ} (hu : Function.Injective u) {i j : Fin (m + 1)} (hij : i < j)
    (hlt : u j < u i) (hb : ∀ t, ¬ (u j < u t ∧ u t < u i)) :
    del c i u = del c i (u ∘ swap i j) := by
  set z : Fin (m + 2) → ℤ :=
    j.castSucc.insertNth (α := fun _ => ℤ) (2 * u j + 1) (fun t => 2 * u t) with hzdef
  have zq : z j.castSucc = 2 * u j + 1 := by rw [hzdef]; exact Fin.insertNth_apply_same _ _ _
  have zs : ∀ t, z (j.castSucc.succAbove t) = 2 * u t := fun t => by
    rw [hzdef]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℤ) _ _ _ _
  have hall : ∀ P : ℤ → Prop, P (2 * u j + 1) → (∀ t, P (2 * u t)) → ∀ r, P (z r) := by
    intro P h0 h1 r
    rcases Fin.eq_self_or_eq_succAbove j.castSucc r with rfl | ⟨t, rfl⟩
    · rw [zq]; exact h0
    · rw [zs]; exact h1 t
  have hz : Function.Injective z := by
    intro a b h
    rcases Fin.eq_self_or_eq_succAbove j.castSucc a with rfl | ⟨s, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove j.castSucc b with rfl | ⟨t, rfl⟩
    · rfl
    · rw [zq, zs] at h; omega
    · rw [zq, zs] at h; omega
    · rw [zs, zs] at h; rw [hu (show u s = u t by omega)]
  have ci : j.castSucc.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by simpa using hij)
  have cj : j.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
  have zi : z i.castSucc = 2 * u i := by rw [← ci, zs]
  have zj : z j.succ = 2 * u j := by rw [← cj, zs]
  have B1 : ∀ r, ¬ (z j.succ < z r ∧ z r < z j.castSucc) := by
    rw [zj, zq]; exact hall (fun v => ¬ (_ ∧ v < _)) (by omega) fun t => by omega
  have B2 : ∀ r, ¬ (z j.castSucc < z r ∧ z r < z i.castSucc) := by
    rw [zq, zi]; exact hall (fun v => ¬ (_ ∧ v < _)) (by omega) fun t => by have := hb t; omega
  have H := hexagon hS hz hij le_rfl (by rw [zj, zq]; omega) (by rw [zq, zi]; omega) B1 B2
  have cjj : j.succ.succAbove j = j.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)
  have cji : j.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)
  have S := star hS hD (hz.comp (Fin.succAbove_right_injective (p := j.succ))) hij
    (by simp only [Function.comp_apply]; rw [cjj, cji, zq, zi]; omega)
    (by intro t; simp only [Function.comp_apply]; rw [cjj, cji]; exact B2 _)
  have V : z ∘ j.castSucc.succAbove = fun t => 2 * u t := funext zs
  rw [V] at H
  have e1 : del c i (fun t => 2 * u t) = del c i u := del_congr c i (two_inj hu) (same_two u)
  have e2 : del c i ((fun t => 2 * u t) ∘ swap i j) = del c i (u ∘ swap i j) :=
    del_congr c i ((two_inj hu).comp (swap i j).injective) (same_two (u ∘ swap i j))
  rw [e1, e2] at H
  linear_combination H - S

theorem del_swap {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c) (hD : Split c)
    {u : Fin (m + 1) → ℤ} (hu : Function.Injective u) (i : Fin (m + 1)) {p q : Fin (m + 1)}
    (hlt : u q < u p) (hb : ∀ t, ¬ (u q < u t ∧ u t < u p)) :
    del c i u = del c i (u ∘ swap p q) := by
  have key : ∀ {u : Fin (m + 1) → ℤ}, Function.Injective u → ∀ {p q : Fin (m + 1)}, p < q →
      u q < u p → (∀ t, ¬ (u q < u t ∧ u t < u p)) → del c i u = del c i (u ∘ swap p q) := by
    intro u hu p q hpq hlt hb
    by_cases hp : i = p
    · subst hp; exact del_cross hS hD hu hpq hlt hb
    by_cases hq : i = q
    · subst hq
      have h1 := del_cross hS hD hu hpq hlt hb
      have h2 := star hS hD hu hpq hlt hb
      linear_combination -h1 - h2
    · exact del_swap_off hS hD hu hpq hp hq hlt hb
  have hne : p ≠ q := by rintro rfl; exact lt_irrefl _ hlt
  rcases lt_or_gt_of_ne hne with h | h
  · exact key hu h hlt hb
  · have h1 := key (hu.comp (swap p q).injective) h (by simpa using hlt) (by
      intro t; simpa using hb (swap p q t))
    have h2 : (u ∘ swap p q) ∘ swap q p = u := by
      funext t; simp [swap_comm q p]
    rw [h2] at h1
    exact h1.symm

/-! ### Functions invariant under swaps of neighbouring values -/

lemma const_of_swap {N : ℕ} {h : Perm (Fin (N + 1)) → K}
    (hh : ∀ (v : Fin N) π, h (swap v.castSucc v.succ * π) = h π) (π : Perm (Fin (N + 1))) :
    h π = h 1 := by
  have key : ∀ σ ∈ Submonoid.closure (Set.range fun i : Fin N => swap i.castSucc i.succ),
      ∀ π, h (σ * π) = h π := by
    intro σ hσ
    induction hσ using Submonoid.closure_induction with
    | mem x hx => obtain ⟨v, rfl⟩ := hx; exact hh v
    | one => intro π; rw [one_mul]
    | mul x y _ _ hx hy => intro π; rw [mul_assoc, hx, hy]
  have := key π (by rw [Perm.mclosure_swap_castSucc_succ]; trivial) 1
  rwa [mul_one] at this

lemma wd_swap {N : ℕ} (v : Fin N) (π : Perm (Fin (N + 1))) :
    wd (swap v.castSucc v.succ * π) = wd π ∘ swap (π.symm v.succ) (π.symm v.castSucc) := by
  funext t
  have : swap v.castSucc v.succ * π = π * swap (π.symm v.succ) (π.symm v.castSucc) := by
    rw [mul_swap_eq_swap_mul, apply_symm_apply, apply_symm_apply, swap_comm]
  rw [this]
  rfl

lemma wd_lt {N : ℕ} (v : Fin N) (π : Perm (Fin (N + 1))) :
    wd π (π.symm v.castSucc) < wd π (π.symm v.succ) := by simp [wd]

lemma wd_btw {N : ℕ} (v : Fin N) (π : Perm (Fin (N + 1))) (t : Fin (N + 1)) :
    ¬ (wd π (π.symm v.castSucc) < wd π t ∧ wd π t < wd π (π.symm v.succ)) := by
  simp only [wd, apply_symm_apply, Fin.val_castSucc, Fin.val_succ]
  omega

theorem del_const {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c) (hD : Split c)
    (i : Fin (m + 1)) {u : Fin (m + 1) → ℤ} (hu : Function.Injective u) :
    del c i u = del c i (wd 1) := by
  rw [del_congr c i hu (same_ordOf hu)]
  refine const_of_swap (h := fun π => del c i (wd π)) (fun v π => ?_) (ordOf u)
  show del c i (wd (swap v.castSucc v.succ * π)) = del c i (wd π)
  rw [wd_swap]
  exact (del_swap hS hD (wd_inj π) i (wd_lt v π) (wd_btw v π)).symm

/-! ### The Lehmer digits -/

/-- The number of smaller letters to the right of slot `i`. -/
def digit (i : Fin (m + 1)) (π : Perm (Fin (m + 2))) : ℕ :=
  (univ.filter fun s => i.castSucc < s ∧ π s < π i.castSucc).card

lemma digit_swap {π π' : Perm (Fin (m + 2))} {v : Fin (m + 1)} {a : Fin (m + 1)}
    {b : Fin (m + 2)} (hab : a.castSucc < b) (ha : π a.castSucc = v.succ) (hb : π b = v.castSucc)
    (hπ : π' = swap v.castSucc v.succ * π) (i : Fin (m + 1)) :
    digit i π = digit i π' + if i = a then 1 else 0 := by
  have oth : ∀ t, t ≠ a.castSucc → t ≠ b → π' t = π t ∧ (π t : ℕ) ≠ v ∧ (π t : ℕ) ≠ v + 1 := by
    intro t h1 h2
    have h3 : π t ≠ v.succ := fun h => h1 (π.injective (h.trans ha.symm))
    have h4 : π t ≠ v.castSucc := fun h => h2 (π.injective (h.trans hb.symm))
    refine ⟨by rw [hπ, Perm.mul_apply, swap_apply_of_ne_of_ne h4 h3], fun h => h4 (Fin.ext h),
      fun h => h3 (Fin.ext (by simpa using h))⟩
  have pa : π' a.castSucc = v.castSucc := by rw [hπ, Perm.mul_apply, ha, swap_apply_right]
  have pb : π' b = v.succ := by rw [hπ, Perm.mul_apply, hb, swap_apply_left]
  unfold digit
  by_cases hi : i = a
  · rw [if_pos hi, hi]
    have : (univ.filter fun s => a.castSucc < s ∧ π s < π a.castSucc) =
        insert b (univ.filter fun s => a.castSucc < s ∧ π' s < π' a.castSucc) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hs : s = b
      · subst hs
        rw [ha, hb]
        exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hab, Fin.castSucc_lt_succ⟩⟩
      · constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨h3, h4, h5⟩ := oth s h1.ne' hs
          refine Or.inr ⟨h1, ?_⟩
          rw [h3, pa]
          rw [ha] at h2
          rw [Fin.lt_def] at h2 ⊢
          simp only [Fin.val_succ, Fin.val_castSucc] at h2 ⊢
          omega
        · rintro (h1 | ⟨h1, h2⟩)
          · exact absurd h1 hs
          · obtain ⟨h3, h4, h5⟩ := oth s h1.ne' hs
            refine ⟨h1, ?_⟩
            rw [h3, pa] at h2
            rw [ha]
            rw [Fin.lt_def] at h2 ⊢
            simp only [Fin.val_succ, Fin.val_castSucc] at h2 ⊢
            omega
    rw [this, card_insert_of_notMem]
    simp only [mem_filter, mem_univ, true_and, not_and]
    intro _
    rw [pa, pb, Fin.lt_def]
    simp
  · rw [if_neg hi, add_zero]
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    have hia : i.castSucc ≠ a.castSucc := fun h => hi (Fin.castSucc_injective _ h)
    refine and_congr_right fun his => ?_
    by_cases hib : i.castSucc = b
    · have hsa : s ≠ a.castSucc := by
        rintro rfl
        rw [hib] at his
        exact lt_asymm his hab
      have hsb : s ≠ b := by rintro rfl; exact his.ne hib
      obtain ⟨h3, h4, h5⟩ := oth s hsa hsb
      rw [hib, pb, hb, h3, Fin.lt_def, Fin.lt_def]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    · obtain ⟨h3, h4, h5⟩ := oth i.castSucc hia hib
      rw [h3]
      by_cases hsa : s = a.castSucc
      · rw [hsa, pa, ha, Fin.lt_def, Fin.lt_def]
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      by_cases hsb : s = b
      · rw [hsb, pb, hb, Fin.lt_def, Fin.lt_def]
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      · rw [(oth s hsa hsb).1]

/-- A function that satisfies the swap condition and splits along the last two slots is a
combination of `1` and the Lehmer digits. -/
theorem mem_span_digits {c : Perm (Fin (m + 2)) → K} (hS : LehmerSwap.SwapCond c)
    (hD : Split c) :
    ∃ (k : K) (nu : Fin (m + 1) → K), ∀ π, c π = k + ∑ i, nu i * (digit i π : K) := by
  set nu : Fin (m + 1) → K := fun i => del c i (wd 1) with hnu
  set e : Perm (Fin (m + 2)) → K := fun π => c π - ∑ i, nu i * (digit i π : K) with he
  have key : ∀ (v : Fin (m + 1)) (π : Perm (Fin (m + 2))),
      π.symm v.succ < π.symm v.castSucc → e (swap v.castSucc v.succ * π) = e π := by
    intro v π h
    obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 (h.trans_le (Fin.le_last _)).ne
    have h1 := step hS (wd_inj π) (i := a) (s := π.symm v.castSucc) (by rw [ha]; exact h)
      (by rw [ha]; exact wd_lt v π) (by rw [ha]; exact wd_btw v π)
    rw [ha, ← wd_swap, del_const hS hD a ((wd_inj π).comp Fin.succAbove_right_injective)] at h1
    unfold cv at h1
    rw [ordOf_wd, ordOf_wd] at h1
    have h2 : ∑ i, nu i * (digit i π : K) =
        ∑ i, nu i * (digit i (swap v.castSucc v.succ * π) : K) + nu a := by
      have h3 : ∀ i, nu i * (digit i π : K) =
          nu i * (digit i (swap v.castSucc v.succ * π) : K) + if i = a then nu i else 0 := by
        intro i
        rw [digit_swap (a := a) (b := π.symm v.castSucc) (by rw [ha]; exact h)
          (by rw [ha, apply_symm_apply]) (apply_symm_apply _ _) rfl i]
        split_ifs <;> push_cast <;> ring
      rw [sum_congr rfl fun i _ => h3 i, sum_add_distrib, sum_ite_eq' univ a nu,
        if_pos (mem_univ a)]
    show c _ - _ = c π - _
    rw [h2]
    linear_combination -h1
  have inv : ∀ (v : Fin (m + 1)) (π : Perm (Fin (m + 2))),
      e (swap v.castSucc v.succ * π) = e π := by
    intro v π
    have hne : π.symm v.succ ≠ π.symm v.castSucc := fun h =>
      (Fin.castSucc_lt_succ (i := v)).ne (π.symm.injective h).symm
    rcases lt_or_gt_of_ne hne with h | h
    · exact key v π h
    · have h1 := key v (swap v.castSucc v.succ * π) (by
        rw [← Perm.inv_def, mul_inv_rev, swap_inv, Perm.mul_apply, Perm.mul_apply, swap_apply_right,
          swap_apply_left]
        exact h)
      rw [← mul_assoc, swap_mul_self, one_mul] at h1
      exact h1.symm
  refine ⟨e 1, nu, fun π => ?_⟩
  rw [← const_of_swap inv π, he]
  ring

end LehmerLast
