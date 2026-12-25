import Mathlib.Combinatorics.Enumerative.DyckWord
import Proofs.DexCount

/-!
# The dexter order on Dyck words, and Chapoton's conjecture

This file transfers the result on trees to Mathlib's `DyckWord`, where the dexter order is defined
literally by sliding movable subpaths.
-/

open Relation

namespace Dexter

open T

/-- An up step. -/
local notation "𝐮" => DyckStep.U
/-- A down step. -/
local notation "𝐝" => DyckStep.D

/-- A cover of the dexter order: a subpath `𝐮 y 𝐝` preceded by a down step, and which is a suffix or
is followed by an up step, is exchanged with `i ≥ 1` of the down steps just before it. -/
def Cover (w w' : DyckWord) : Prop :=
  ∃ (A C : List DyckStep) (y : DyckWord) (i : ℕ), 0 < i ∧ (C = [] ∨ ∃ C', C = 𝐮 :: C') ∧
    w.toList = A ++ List.replicate i 𝐝 ++ y.nest.toList ++ C ∧
    w'.toList = A ++ y.nest.toList ++ List.replicate i 𝐝 ++ C

/-- The dexter order on Dyck words. -/
def DexterLE : DyckWord → DyckWord → Prop := ReflTransGen Cover

/-- The Dyck word of a tree, by decomposition along the last block. -/
def path : T → DyckWord
  | nil => 0
  | node a t => path a + (path t).nest

/-- The underlying list of steps. -/
def pt (t : T) : List DyckStep := (path t).toList

@[simp] lemma pt_nil : pt nil = [] := rfl

lemma nest_toList (y : DyckWord) : y.nest.toList = 𝐮 :: (y.toList ++ [𝐝]) := rfl

@[simp] lemma pt_node (a t : T) : pt (node a t) = pt a ++ 𝐮 :: (pt t ++ [𝐝]) := rfl

lemma pt_count (t : T) : (pt t).count 𝐮 = (pt t).count 𝐝 := (path t).count_U_eq_count_D

lemma prefix_count {w : DyckWord} {p s : List DyckStep} (h : w.toList = p ++ s) :
    p.count 𝐝 ≤ p.count 𝐮 := by
  have := w.count_D_le_count_U p.length
  rwa [h, List.take_left] at this

lemma split_aux {a s e r : List DyckStep} {y : DyckWord} (ha : a.count 𝐮 = a.count 𝐝)
    (hb : (a ++ e).count 𝐮 = (a ++ e).count 𝐝) (h : 𝐮 :: (y.toList ++ [𝐝]) = e ++ 𝐮 :: (r ++ [𝐝]))
    (_ : s = s) : e = [] := by
  cases e with
  | nil => rfl
  | cons x e =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h' : y.toList ++ [𝐝] = (e ++ 𝐮 :: r) ++ [𝐝] := by simpa using h
    have h2 := prefix_count (List.append_cancel_right h')
    simp only [List.count_append, List.count_cons_self, List.count_cons_of_ne (show 𝐮 ≠ 𝐝 by simp)]
      at hb
    omega

lemma nest_unique {a b s t : DyckWord} (h : a + s.nest = b + t.nest) : a = b ∧ s = t := by
  have h' : a.toList ++ 𝐮 :: (s.toList ++ [𝐝]) = b.toList ++ 𝐮 :: (t.toList ++ [𝐝]) :=
    congrArg DyckWord.toList h
  have key : a = b := by
    rcases List.append_eq_append_iff.1 h' with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · have := split_aux (s := []) a.count_U_eq_count_D (h1 ▸ b.count_U_eq_count_D) h2 rfl
      subst this
      exact DyckWord.ext (by simpa using h1.symm)
    · have := split_aux (s := []) b.count_U_eq_count_D (h1 ▸ a.count_U_eq_count_D) h2 rfl
      subst this
      exact DyckWord.ext (by simpa using h1)
  subst key
  refine ⟨rfl, DyckWord.ext ?_⟩
  simpa using h'

lemma path_injective : Function.Injective path := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | node b u =>
      have := congrArg DyckWord.semilength h
      simp [path] at this
  | node a s h1 h2 =>
    intro t h
    cases t with
    | nil =>
      have := congrArg DyckWord.semilength h
      simp [path] at this
    | node b u =>
      obtain ⟨h3, h4⟩ := nest_unique h
      rw [h1 h3, h2 h4]

lemma exists_path_add (s t : T) : ∃ r, path r = path s + path t := by
  induction t with
  | nil => exact ⟨s, by simp [path]⟩
  | node a t ih _ =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨node r t, by simp [path, hr, add_assoc]⟩

lemma path_surjective : Function.Surjective path := by
  have key : ∀ n, ∀ w : DyckWord, w.semilength ≤ n → ∃ t, path t = w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      by_cases h : w = 0
      · exact ⟨nil, h.symm⟩
      · have e := congrArg DyckWord.semilength (DyckWord.nest_insidePart_add_outsidePart h)
        simp at e; omega
    | succ n ih =>
      intro w hw
      by_cases h : w = 0
      · exact ⟨nil, h.symm⟩
      · have e := DyckWord.nest_insidePart_add_outsidePart h
        have e' := congrArg DyckWord.semilength e
        simp only [DyckWord.semilength_add, DyckWord.semilength_nest] at e'
        obtain ⟨s, hs⟩ := ih w.insidePart (by omega)
        obtain ⟨t, ht⟩ := ih w.outsidePart (by omega)
        obtain ⟨r, hr⟩ := exists_path_add (node nil s) t
        exact ⟨r, by rw [hr, path, hs, ht, path, zero_add, e]⟩
  exact fun w => key _ w le_rfl

/-- Trees and Dyck words are in bijection. -/
noncomputable def pathEquiv : T ≃ DyckWord := Equiv.ofBijective path ⟨path_injective, path_surjective⟩

/-! ### Covers -/

/-- The word of `p` without its final run of `len p` down steps. -/
def opn : T → List DyckStep
  | nil => []
  | node a t => pt a ++ 𝐮 :: opn t

lemma pt_app (p q : T) : pt (app p q) = opn p ++ pt q ++ List.replicate (len p) 𝐝 := by
  induction p with
  | nil => simp [opn]
  | node a t _ ih => simp [opn, ih, List.replicate_succ']

lemma step_word {b : Bool} {s s' : T} (h : Step b s s') :
    ∃ (A C : List DyckStep) (y : DyckWord) (i : ℕ), 0 < i ∧
      ((b = true ∧ C = []) ∨ ∃ C', C = 𝐮 :: C') ∧
      pt s = A ++ List.replicate i 𝐝 ++ y.nest.toList ++ C ∧
      pt s' = A ++ y.nest.toList ++ List.replicate i 𝐝 ++ C := by
  induction h with
  | @top p q s hp =>
    refine ⟨opn p ++ pt q, [], path s, len p, ?_, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · cases p with
      | nil => exact absurd rfl hp
      | node a t => simp
    · rw [pt_node, pt_app]; simp [nest_toList, pt]
    · simp only [pt_app, pt_node, nest_toList, List.append_nil, List.append_assoc]; rfl
  | @kid b a a' t _ ih =>
    obtain ⟨A, C, y, i, hi, hC, h1, h2⟩ := ih
    refine ⟨A, C ++ 𝐮 :: (pt t ++ [𝐝]), y, i, hi, Or.inr ?_, ?_, ?_⟩
    · rcases hC with ⟨-, rfl⟩ | ⟨C', rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rw [pt_node, h1]; simp
    · rw [pt_node, h2]; simp
  | @tail b a t t' _ ih =>
    obtain ⟨A, C, y, i, hi, hC, h1, h2⟩ := ih
    rcases hC with ⟨h, -⟩ | ⟨C', rfl⟩
    · exact absurd h (by simp)
    refine ⟨pt a ++ 𝐮 :: A, 𝐮 :: (C' ++ [𝐝]), y, i, hi, Or.inr ⟨_, rfl⟩, ?_, ?_⟩
    · rw [pt_node, h1]; simp
    · rw [pt_node, h2]; simp

lemma downs_suffix {A w e : List DyckStep} {i : ℕ} (h : A ++ List.replicate i 𝐝 = w ++ 𝐮 :: e) :
    ∃ A', e = A' ++ List.replicate i 𝐝 ∧ A = w ++ 𝐮 :: A' := by
  rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · have : 𝐮 ∈ List.replicate i 𝐝 := by rw [h2]; simp
    exact absurd (List.eq_of_mem_replicate this) (by simp)
  · cases c with
    | nil =>
      have : 𝐮 ∈ List.replicate i 𝐝 := by
        have h2' : 𝐮 :: e = List.replicate i 𝐝 := by simpa using h2
        rw [← h2']; simp
      exact absurd (List.eq_of_mem_replicate this) (by simp)
    | cons x c =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨c, rfl, h1⟩

lemma tail_downs {a : T} {A : List DyckStep} {i : ℕ} (h : pt a = A ++ List.replicate i 𝐝) :
    ∃ p q, a = app p q ∧ len p = i := by
  induction a generalizing A i with
  | nil =>
    refine ⟨nil, nil, rfl, ?_⟩
    have h' := congrArg List.length h
    rw [pt_nil, List.length_append, List.length_replicate, List.length_nil] at h'
    rw [len_nil]; omega
  | node b s _ ih =>
    cases i with
    | zero => exact ⟨nil, _, rfl, rfl⟩
    | succ i =>
      rw [pt_node, List.replicate_succ'] at h
      have h' : (pt b ++ 𝐮 :: pt s) ++ [𝐝] = (A ++ List.replicate i 𝐝) ++ [𝐝] := by simpa using h
      obtain ⟨A', h1, -⟩ := downs_suffix (List.append_cancel_right h').symm
      obtain ⟨p, q, rfl, hp⟩ := ih h1
      exact ⟨node b p, q, rfl, by simp [hp]⟩

/-- A slide at the very end of the word. -/
lemma cover_end {s : T} {A : List DyckStep} {y : DyckWord} {i : ℕ} (hi : 0 < i)
    (h : pt s = A ++ List.replicate i 𝐝 ++ y.nest.toList) :
    ∃ s', Step true s s' ∧ pt s' = A ++ y.nest.toList ++ List.replicate i 𝐝 := by
  cases s with
  | nil => exact absurd (congrArg List.length h) (by simp [nest_toList])
  | node a t =>
    have hc : (A ++ List.replicate i 𝐝).count 𝐮 = (A ++ List.replicate i 𝐝).count 𝐝 := by
      have h1 := pt_count (node a t)
      have h2 := y.nest.count_U_eq_count_D
      rw [h, List.count_append, List.count_append (l₂ := y.nest.toList)] at h1
      omega
    let a' : DyckWord := ⟨A ++ List.replicate i 𝐝, hc, fun k => by
      have h1 := (path (node a t)).count_D_le_count_U (min k (A ++ List.replicate i 𝐝).length)
      have h2 : (path (node a t)).toList = A ++ List.replicate i 𝐝 ++ y.nest.toList := h
      rw [h2, List.take_append_of_le_length (min_le_right _ _)] at h1
      rcases le_total k (A ++ List.replicate i 𝐝).length with hk | hk
      · rwa [min_eq_left hk] at h1
      · rw [min_eq_right hk, List.take_length] at h1
        rwa [List.take_of_length_le hk]⟩
    have h3 : path a + (path t).nest = a' + y.nest := DyckWord.ext h
    obtain ⟨h4, rfl⟩ := nest_unique h3
    have h5 : pt a = A ++ List.replicate i 𝐝 := congrArg DyckWord.toList h4
    obtain ⟨p, q, rfl, hp⟩ := tail_downs h5
    refine ⟨app p (node q t), Step.top q t ?_, ?_⟩
    · rintro rfl; rw [len_nil] at hp; omega
    · rw [pt_app, hp] at h5
      have h6 : opn p ++ pt q = A := List.append_cancel_right h5
      rw [pt_app, pt_node, hp, ← List.append_assoc, h6]; rfl

/-- A slide followed by an up step. -/
lemma cover_mid {s : T} {A C : List DyckStep} {y : DyckWord} {i : ℕ} (hi : 0 < i)
    (h : pt s = A ++ List.replicate i 𝐝 ++ y.nest.toList ++ 𝐮 :: C) :
    ∃ s', Step false s s' ∧
      pt s' = A ++ y.nest.toList ++ List.replicate i 𝐝 ++ 𝐮 :: C := by
  induction s generalizing A C with
  | nil => exact absurd (congrArg List.length h) (by simp)
  | node a t iha iht =>
    have hend : pt a = A ++ List.replicate i 𝐝 ++ y.nest.toList → C = pt t ++ [𝐝] →
        ∃ s', Step false (node a t) s' ∧
          pt s' = A ++ y.nest.toList ++ List.replicate i 𝐝 ++ 𝐮 :: C := by
      rintro h1 rfl
      obtain ⟨a', h2, h3⟩ := cover_end hi h1
      exact ⟨node a' t, Step.kid t h2, by rw [pt_node, h3]⟩
    rw [pt_node] at h
    rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · cases c with
      | nil => exact hend (by simpa using h1.symm) (by simpa using h2.symm)
      | cons x c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        obtain ⟨C₀, rfl, h3⟩ : ∃ C₀, C = C₀ ++ [𝐝] ∧ pt t = c ++ 𝐮 :: C₀ := by
          rcases List.eq_nil_or_concat C with rfl | ⟨C₀, z, rfl⟩
          · have := congrArg List.getLast? h2
            simp at this
          · have h4 : pt t ++ [𝐝] = (c ++ 𝐮 :: C₀) ++ [z] := by simpa using h2
            obtain ⟨h5, h6⟩ := List.append_inj' h4 rfl
            simp only [List.cons.injEq, and_true] at h6
            exact ⟨C₀, by simp [h6], h5⟩
        have hpre : c.count 𝐝 ≤ c.count 𝐮 := prefix_count (w := path t) h3
        rcases List.append_eq_append_iff.1 h1 with ⟨e, h4, h5⟩ | ⟨e, h4, h5⟩
        · exfalso
          have h6 := prefix_count h5
          have h7 := y.nest.count_U_eq_count_D
          rw [h5] at h7
          simp [List.count_append] at h7
          omega
        · cases e with
          | nil =>
            exfalso
            have h7 := y.nest.count_U_eq_count_D
            rw [show y.nest.toList = 𝐮 :: c by simpa using h5.symm] at h7
            simp at h7
            omega
          | cons z e =>
            simp only [List.cons_append, List.cons.injEq] at h5
            obtain ⟨rfl, rfl⟩ := h5
            obtain ⟨A', rfl, rfl⟩ := downs_suffix h4
            obtain ⟨t', h6, h7⟩ := iht h3
            exact ⟨node a t', Step.tail a h6, by rw [pt_node, h7]; simp⟩
    · cases c with
      | nil => exact hend (by simpa using h1) (by simpa using h2)
      | cons x c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨a', h3, h4⟩ := iha h1
        exact ⟨node a' t, Step.kid t h3.to_true, by rw [pt_node, h4]; simp⟩

lemma cover_iff {s : T} {w : DyckWord} : Cover (path s) w ↔ ∃ s', Step true s s' ∧ path s' = w := by
  constructor
  · rintro ⟨A, C, y, i, hi, rfl | ⟨C', rfl⟩, h1, h2⟩
    · rw [List.append_nil] at h1 h2
      obtain ⟨s', h3, h4⟩ := cover_end hi h1
      exact ⟨s', h3, DyckWord.ext (by rw [h2]; exact h4)⟩
    · obtain ⟨s', h3, h4⟩ := cover_mid hi h1
      exact ⟨s', h3.to_true, DyckWord.ext (by rw [h2]; exact h4)⟩
  · rintro ⟨s', h, rfl⟩
    obtain ⟨A, C, y, i, hi, hC, h1, h2⟩ := step_word h
    exact ⟨A, C, y, i, hi, hC.imp (fun h => h.2) id, h1, h2⟩

lemma dexterLE_iff {s : T} {w : DyckWord} : DexterLE (path s) w ↔ ∃ s', U s s' ∧ path s' = w := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨s, .refl, rfl⟩
    | tail _ h ih =>
      obtain ⟨s', h1, rfl⟩ := ih
      obtain ⟨s'', h2, rfl⟩ := cover_iff.1 h
      exact ⟨s'', h1.tail h2, rfl⟩
  · rintro ⟨s', h, rfl⟩
    exact h.lift path fun _ _ h => cover_iff.2 ⟨_, h, rfl⟩

/-! ### The bijection `κ` -/

/-- Graft `x` on the second leaf from the right (the left leaf of the last node of the right
branch, when this is a leaf). -/
def graft (x : T) : T → T
  | nil => nil
  | node a nil => node (match a with | nil => x | node b c => node b c) nil
  | node a (node b t) => node a (graft x (node b t))

/-- Chapoton's bijection from Dyck paths to binary trees. -/
noncomputable def kap (w : DyckWord) : T := kappa (pathEquiv.symm w)

lemma kap_path (s : T) : kap (path s) = kappa s := by
  rw [kap, show path s = pathEquiv s from rfl, Equiv.symm_apply_apply]

/-- The empty path is sent to the leaf. -/
theorem kap_zero : kap 0 = nil := kap_path nil

/-- For `w = 1 w' 0`, add one node on the rightmost leaf of `κ w'`. -/
theorem kap_nest (w : DyckWord) : kap w.nest = app (kap w) (node nil nil) := by
  obtain ⟨s, rfl⟩ := path_surjective w
  rw [show (path s).nest = path (node nil s) by simp [path], kap_path, kap_path]
  rfl

lemma graft_snoc (x t : T) : graft x (app t (node nil nil)) = app t (node x nil) := by
  induction t with
  | nil => rfl
  | node a t _ ih =>
    cases t with
    | nil => rfl
    | node b t => simpa [graft] using ih

/-- If the last block of `w₁ w₂` is `w₂ = 1 z 0`, graft `κ w₁` on the second leaf from the right of
`κ w₂`. -/
theorem kap_add_nest (w z : DyckWord) : kap (w + z.nest) = graft (kap w) (kap z.nest) := by
  obtain ⟨s, rfl⟩ := path_surjective w
  obtain ⟨t, rfl⟩ := path_surjective z
  rw [kap_nest, graft_snoc, show path s + (path t).nest = path (node s t) from rfl, kap_path,
    kap_path, kap_path]
  rfl

theorem kap_bijective : Function.Bijective kap :=
  (Function.Involutive.bijective kappa_kappa).comp pathEquiv.symm.bijective

/-- **Chapoton's conjecture** (arXiv:1809.10981, Conjecture 6.4). The size of the dexter upper ideal
with minimum `w` is the number of modern intervals with minimum `κ w` in the Tamari lattice. -/
theorem chapoton_conjecture (w : DyckWord) :
    {w' | DexterLE w w'}.ncard = {t | Modern (kap w) t}.ncard := by
  obtain ⟨s, rfl⟩ := path_surjective w
  have : {w' | DexterLE (path s) w'} = path '' {u | U s u} := by
    ext w'
    simp only [Set.mem_ofPred_eq, Set.mem_image, dexterLE_iff]
  rw [this, Set.ncard_image_of_injective _ path_injective, kap_path, card_upper_eq_card_modern]

end Dexter
