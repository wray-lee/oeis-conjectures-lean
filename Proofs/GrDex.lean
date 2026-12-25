import Proofs.DexMain

/-!
# The greedy Tamari poset is anti-isomorphic to the dexter poset

Both orders are described on binary trees (`path (node a t)` is `a · 1 · t · 0`); the left-right
symmetry of binary trees exchanges the greedy moves with the reversed dexter moves.
-/

open Relation

namespace Dexter

open T

/-- An up step. -/
local notation "𝐮" => DyckStep.U
/-- A down step. -/
local notation "𝐝" => DyckStep.D

/-- A greedy Tamari rotation: a down step is exchanged with the largest (nonempty) Dyck word `D`
following it; that `D` is the largest one means that it is not followed by an up step. -/
def GreedyCover (w w' : DyckWord) : Prop :=
  ∃ (A C : List DyckStep) (D : DyckWord), D ≠ 0 ∧ (∀ C', C ≠ 𝐮 :: C') ∧
    w.toList = A ++ 𝐝 :: (D.toList ++ C) ∧ w'.toList = A ++ (D.toList ++ 𝐝 :: C)

/-- The greedy Tamari order on Dyck words. -/
def GreedyLE : DyckWord → DyckWord → Prop := ReflTransGen GreedyCover

/-- The left-right symmetry of binary trees. -/
def mir : T → T
  | nil => nil
  | node a t => node (mir t) (mir a)

@[simp] lemma mir_mir (t : T) : mir (mir t) = t := by
  induction t with
  | nil => rfl
  | node a t h1 h2 => simp [mir, h1, h2]

/-- Concatenation of the paths. -/
def cat (x : T) : T → T
  | nil => x
  | node a t => node (cat x a) t

lemma path_cat (x p : T) : path (cat x p) = path x + path p := by
  induction p with
  | nil => simp [cat, path]
  | node a t ih _ => simp [cat, path, ih, add_assoc]

lemma mir_cat (x p : T) : mir (cat x p) = app (mir p) (mir x) := by
  induction p with
  | nil => rfl
  | node a t ih _ => simp [cat, mir, ih]

/-- The greedy moves on trees; `GStep false` is a move which is still allowed when the path is
followed by an up step. -/
inductive GStep : Bool → T → T → Prop
  | top {p : T} (s q : T) : p ≠ nil → GStep true (cat (node s q) p) (node s (cat q p))
  | kid {b : Bool} (a : T) {t t' : T} : GStep true t t' → GStep b (node a t) (node a t')
  | tail {b : Bool} {a a' : T} (t : T) : GStep false a a' → GStep b (node a t) (node a' t)

lemma mir_ne {p : T} (h : p ≠ nil) : mir p ≠ nil := by
  cases p with
  | nil => exact absurd rfl h
  | node a t => simp [mir]

lemma GStep.mir {b : Bool} {s t : T} (h : GStep b s t) : Step b (mir t) (mir s) := by
  induction h with
  | @top p s q hp =>
    rw [mir_cat, Dexter.mir, Dexter.mir, mir_cat]
    exact Step.top _ _ (mir_ne hp)
  | kid a _ ih => exact Step.kid _ ih
  | tail t _ ih => exact Step.tail _ ih

lemma Step.mir {b : Bool} {s t : T} (h : Step b s t) : GStep b (mir t) (mir s) := by
  induction h with
  | @top p q s hp =>
    have := GStep.top (Dexter.mir s) (Dexter.mir q) (mir_ne hp)
    rwa [← mir_mir (cat _ _), ← mir_mir (cat (Dexter.mir q) _), mir_cat, mir_cat, Dexter.mir, mir_mir,
      mir_mir, mir_mir] at this
  | kid t _ ih => exact GStep.kid _ ih
  | tail a _ ih => exact GStep.tail _ ih

lemma gstep_iff {b : Bool} {s t : T} : GStep b s t ↔ Step b (mir t) (mir s) :=
  ⟨GStep.mir, fun h => by simpa using h.mir⟩

lemma GStep.to_true {s t : T} (h : GStep false s t) : GStep true s t := by
  cases h with
  | kid a h => exact .kid a h
  | tail t h => exact .tail t h

lemma pt_cat (x p : T) : pt (cat x p) = pt x ++ pt p := congrArg DyckWord.toList (path_cat x p)

lemma gstep_word {b : Bool} {s s' : T} (h : GStep b s s') :
    ∃ (A C : List DyckStep) (D : DyckWord), D ≠ 0 ∧ ((b = true ∧ C = []) ∨ ∃ C', C = 𝐝 :: C') ∧
      pt s = A ++ 𝐝 :: (D.toList ++ C) ∧ pt s' = A ++ (D.toList ++ 𝐝 :: C) := by
  induction h with
  | @top p s q hp =>
    refine ⟨pt s ++ 𝐮 :: pt q, [], path p, fun h => hp (path_injective (h.trans rfl)),
      Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [pt_cat, pt_node]; simp [pt]
    · rw [pt_node, pt_cat]; simp [pt]
  | kid a _ ih =>
    obtain ⟨A, C, D, hD, hC, h1, h2⟩ := ih
    refine ⟨pt a ++ 𝐮 :: A, C ++ [𝐝], D, hD, Or.inr ?_, by rw [pt_node, h1]; simp,
      by rw [pt_node, h2]; simp⟩
    rcases hC with ⟨-, rfl⟩ | ⟨C', rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨_, rfl⟩
  | tail t _ ih =>
    obtain ⟨A, C, D, hD, hC, h1, h2⟩ := ih
    rcases hC with ⟨h, -⟩ | ⟨C', rfl⟩
    · exact absurd h (by simp)
    exact ⟨A, _, D, hD, Or.inr ⟨C' ++ 𝐮 :: (pt t ++ [𝐝]), rfl⟩, by rw [pt_node, h1]; simp,
      by rw [pt_node, h2]; simp⟩

/-- A greedy move at the end of the word. -/
lemma greedy_end {s : T} {A : List DyckStep} {D : DyckWord} (hD : D ≠ 0)
    (h : pt s = A ++ 𝐝 :: D.toList) :
    ∃ s', GStep true s s' ∧ pt s' = A ++ (D.toList ++ [𝐝]) := by
  have h' : (path s).toList = (A ++ [𝐝]) ++ D.toList := by simpa [pt] using h
  have hc : (A ++ [𝐝]).count 𝐮 = (A ++ [𝐝]).count 𝐝 := by
    have h1 := (path s).count_U_eq_count_D
    have h2 := D.count_U_eq_count_D
    rw [h', List.count_append, List.count_append (l₂ := D.toList)] at h1
    omega
  let x : DyckWord := ⟨A ++ [𝐝], hc, fun k => by
    have h1 := (path s).count_D_le_count_U (min k (A ++ [𝐝]).length)
    rw [h', List.take_append_of_le_length (min_le_right _ _)] at h1
    rcases le_total k (A ++ [𝐝]).length with hk | hk
    · rwa [min_eq_left hk] at h1
    · rw [min_eq_right hk, List.take_length] at h1
      rwa [List.take_of_length_le hk]⟩
  obtain ⟨y, hy⟩ := path_surjective x
  obtain ⟨p, rfl⟩ := path_surjective D
  have hy' : pt y = A ++ [𝐝] := congrArg DyckWord.toList hy
  cases y with
  | nil => simp at hy'
  | node a q =>
    have hs : s = cat (node a q) p := path_injective (DyckWord.ext (by
      rw [path_cat, hy]; exact h'))
    subst hs
    have hA : pt a ++ 𝐮 :: pt q = A := by
      rw [pt_node] at hy'
      exact List.append_cancel_right (bs := [𝐝]) (by simpa using hy')
    refine ⟨_, .top a q (fun h => hD (by rw [h]; rfl)), ?_⟩
    rw [pt_node, pt_cat, ← hA]; simp [pt]

/-- A greedy move followed by a down step. -/
lemma greedy_mid {s : T} {A C : List DyckStep} {D : DyckWord} (hD : D ≠ 0)
    (h : pt s = A ++ 𝐝 :: (D.toList ++ 𝐝 :: C)) :
    ∃ s', GStep false s s' ∧ pt s' = A ++ (D.toList ++ 𝐝 :: 𝐝 :: C) := by
  induction s generalizing A C with
  | nil => simp at h
  | node a t iha iht =>
    rw [pt_node] at h
    rcases List.append_eq_append_iff.1 h with ⟨c, rfl, h2⟩ | ⟨c, h1, h2⟩
    · cases c with
      | nil => simp at h2
      | cons x c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        rcases List.eq_nil_or_concat C with rfl | ⟨C₀, z, rfl⟩
        · have h3 : pt t = c ++ 𝐝 :: D.toList :=
            List.append_cancel_right (bs := [𝐝]) (by simpa using h2)
          obtain ⟨t', h4, h5⟩ := greedy_end hD h3
          exact ⟨_, .kid a h4, by rw [pt_node, h5]; simp⟩
        · have h3 : pt t ++ [𝐝] = (c ++ 𝐝 :: (D.toList ++ 𝐝 :: C₀)) ++ [z] := by simpa using h2
          obtain ⟨h4, h5⟩ := List.append_inj' h3 rfl
          obtain rfl : 𝐝 = z := by simpa using h5
          obtain ⟨t', h6, h7⟩ := iht h4
          exact ⟨_, .kid a h6.to_true, by rw [pt_node, h7]; simp⟩
    · cases c with
      | nil => simp at h2
      | cons x c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        rcases List.append_eq_append_iff.1 h2 with ⟨e, rfl, h3⟩ | ⟨e, h3, h4⟩
        · cases e with
          | nil => simp at h3
          | cons y e =>
            simp only [List.cons_append, List.cons.injEq] at h3
            obtain ⟨rfl, rfl⟩ := h3
            obtain ⟨a', h4, h5⟩ := iha h1
            exact ⟨_, .tail t h4, by rw [pt_node, h5]; simp⟩
        · cases e with
          | nil => simp at h4
          | cons y e =>
            exfalso
            simp only [List.cons_append, List.cons.injEq] at h4
            obtain ⟨rfl, h4⟩ := h4
            have h5 := prefix_count h3
            have h6 := D.count_U_eq_count_D
            rw [h3] at h6
            have h7 : e.count 𝐝 ≤ e.count 𝐮 := by
              rcases List.eq_nil_or_concat C with rfl | ⟨C₀, z, rfl⟩
              · have h8 : pt t = e ++ [] := by simpa using h4
                exact prefix_count (w := path t) h8
              · have h8 : pt t ++ [𝐝] = (e ++ 𝐝 :: C₀) ++ [z] := by simpa using h4
                exact prefix_count (w := path t) (List.append_inj' h8 rfl).1
            simp [List.count_append] at h6
            omega

lemma greedyCover_iff {s : T} {w : DyckWord} :
    GreedyCover (path s) w ↔ ∃ s', GStep true s s' ∧ path s' = w := by
  constructor
  · rintro ⟨A, C, D, hD, hC, h1, h2⟩
    cases C with
    | nil =>
      rw [List.append_nil] at h1
      obtain ⟨s', h3, h4⟩ := greedy_end hD h1
      exact ⟨s', h3, DyckWord.ext (by rw [h2]; exact h4)⟩
    | cons x C =>
      cases x with
      | U => exact absurd rfl (hC C)
      | D =>
        obtain ⟨s', h3, h4⟩ := greedy_mid hD h1
        exact ⟨s', h3.to_true, DyckWord.ext (by rw [h2]; exact h4)⟩
  · rintro ⟨s', h, rfl⟩
    obtain ⟨A, C, D, hD, hC, h1, h2⟩ := gstep_word h
    refine ⟨A, C, D, hD, ?_, h1, h2⟩
    rcases hC with ⟨-, rfl⟩ | ⟨C', rfl⟩ <;> simp

lemma greedyLE_iff {s t : T} : GreedyLE (path s) (path t) ↔ U (mir t) (mir s) := by
  constructor
  · intro h
    suffices ∀ w, GreedyLE (path s) w → ∃ s', U (mir s') (mir s) ∧ path s' = w by
      obtain ⟨s', h1, h2⟩ := this _ h
      rwa [← path_injective h2]
    intro w h
    induction h with
    | refl => exact ⟨s, .refl, rfl⟩
    | tail _ h ih =>
      obtain ⟨s', h1, rfl⟩ := ih
      obtain ⟨s'', h2, rfl⟩ := greedyCover_iff.1 h
      exact ⟨s'', .head h2.mir h1, rfl⟩
  · intro h
    suffices ∀ x, U x (mir s) → GreedyLE (path s) (path (mir x)) by simpa using this _ h
    intro x h
    induction h using ReflTransGen.head_induction_on with
    | refl => rw [mir_mir]; exact .refl
    | head h _ ih => exact ih.tail (greedyCover_iff.2 ⟨_, h.mir, rfl⟩)

/-- The bijection: go from Dyck words to binary trees, perform a left-right symmetry, and come
back. -/
noncomputable def sym (w : DyckWord) : DyckWord := path (mir (pathEquiv.symm w))

lemma sym_path (t : T) : sym (path t) = path (mir t) := by
  rw [sym, show path t = pathEquiv t from rfl, Equiv.symm_apply_apply]

lemma sym_zero : sym 0 = 0 := sym_path nil

/-- The bijection in terms of the last block: `x 1 y 0` is sent to `y' 1 x' 0`. -/
theorem sym_add_nest (x y : DyckWord) : sym (x + y.nest) = sym y + (sym x).nest := by
  obtain ⟨s, rfl⟩ := path_surjective x
  obtain ⟨t, rfl⟩ := path_surjective y
  rw [sym_path, sym_path]
  exact sym_path (node s t)

theorem sym_involutive : Function.Involutive sym := by
  intro w
  obtain ⟨t, rfl⟩ := path_surjective w
  rw [sym_path, sym_path, mir_mir]

lemma semilength_path (t : T) : (path t).semilength = size t := by
  induction t with
  | nil => rfl
  | node a t h1 h2 => simp [path, h1, h2]; omega

lemma size_mir (t : T) : size (mir t) = size t := by
  induction t with
  | nil => rfl
  | node a t h1 h2 => simp [mir, h1, h2]; omega

theorem semilength_sym (w : DyckWord) : (sym w).semilength = w.semilength := by
  obtain ⟨t, rfl⟩ := path_surjective w
  rw [sym_path, semilength_path, semilength_path, size_mir]

/-- `sym` exchanges the greedy Tamari order and the reversed dexter order. -/
theorem greedyLE_iff_dexterLE_sym (w w' : DyckWord) :
    GreedyLE w w' ↔ DexterLE (sym w') (sym w) := by
  obtain ⟨s, rfl⟩ := path_surjective w
  obtain ⟨t, rfl⟩ := path_surjective w'
  rw [greedyLE_iff, sym_path, sym_path, dexterLE_iff]
  constructor
  · exact fun h => ⟨_, h, rfl⟩
  · rintro ⟨x, h, hx⟩
    rwa [← path_injective hx]

/-- **The greedy Tamari poset and the dexter poset on the Dyck words of semilength `n` are
anti-isomorphic** (conjectured by Bousquet-Mélou and Chapoton; Conjecture 7.2.4 of Chenevière's
thesis). -/
theorem greedy_anti_iso_dexter (n : ℕ) :
    ∃ f : {w : DyckWord // w.semilength = n} ≃ {w : DyckWord // w.semilength = n},
      ∀ w w', GreedyLE w.1 w'.1 ↔ DexterLE (f w').1 (f w).1 :=
  ⟨{ toFun := fun w => ⟨sym w.1, (semilength_sym _).trans w.2⟩
     invFun := fun w => ⟨sym w.1, (semilength_sym _).trans w.2⟩
     left_inv := fun w => Subtype.ext (sym_involutive _)
     right_inv := fun w => Subtype.ext (sym_involutive _) },
    fun w w' => greedyLE_iff_dexterLE_sym w.1 w'.1⟩

end Dexter
