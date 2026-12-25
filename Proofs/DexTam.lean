import Mathlib.Data.Finset.NAry
import Mathlib.Data.Finset.Union
import Proofs.DexTree

/-!
# Modern intervals of the Tamari lattice with a given minimum
-/

open Relation

namespace Dexter

open T

/-- Right rotation `(ab)c → a(bc)` anywhere in a binary tree: the covers of the Tamari lattice. -/
inductive Rot : T → T → Prop
  | rot (a b c : T) : Rot (node (node a b) c) (node a (node b c))
  | left {a a' : T} (c : T) : Rot a a' → Rot (node a c) (node a' c)
  | right (a : T) {c c' : T} : Rot c c' → Rot (node a c) (node a c')

/-- The Tamari order. -/
abbrev Tam : T → T → Prop := ReflTransGen Rot

/-- `[s, t]` is a modern interval: it is an interval, and so is its rise, obtained by grafting
`s` on the left leaf and `t` on the right leaf of the tree with one node. -/
def Modern (s t : T) : Prop := Tam s t ∧ Tam (node s nil) (node nil t)

/-- Structural description of the Tamari order. -/
inductive Le : T → T → Prop
  | nil : Le nil nil
  | node {l r p q t : T} : Le l (app p q) → Le r t → Le (node l r) (app p (node q t))

lemma Le_nil {t : T} : Le nil t ↔ t = nil := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

lemma Le_node {l r u : T} :
    Le (node l r) u ↔ ∃ p q t, u = app p (node q t) ∧ Le l (app p q) ∧ Le r t := by
  constructor
  · intro h
    cases h with
    | node h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩
  · rintro ⟨p, q, t, rfl, h1, h2⟩
    exact .node h1 h2

lemma Le.size_eq {s t : T} (h : Le s t) : size t = size s := by
  induction h with
  | nil => rfl
  | node _ _ h1 h2 => simp at h1 ⊢; omega

lemma Le_refl (t : T) : Le t t := by
  induction t with
  | nil => exact .nil
  | node a t h1 h2 => exact Le.node (p := nil) h1 h2

lemma Rot.le {s s' t : T} (h : Rot s s') (h' : Le s' t) : Le s t := by
  induction h generalizing t with
  | rot a b c =>
    obtain ⟨p, q, t₂, rfl, h1, h2⟩ := Le_node.1 h'
    obtain ⟨p₂, q₂, t₃, rfl, h3, h4⟩ := Le_node.1 h2
    have h5 : Le (node a b) (app (app p (node q p₂)) q₂) := by
      simpa using Le.node h1 h3
    simpa using Le.node h5 h4
  | left c _ ih =>
    obtain ⟨p, q, t₂, rfl, h1, h2⟩ := Le_node.1 h'
    exact Le.node (ih h1) h2
  | right a _ ih =>
    obtain ⟨p, q, t₂, rfl, h1, h2⟩ := Le_node.1 h'
    exact Le.node h1 (ih h2)

lemma Tam_left {a a' : T} (c : T) (h : Tam a a') : Tam (node a c) (node a' c) :=
  h.lift (fun z => node z c) fun _ _ => Rot.left c

lemma Tam_right (a : T) {c c' : T} (h : Tam c c') : Tam (node a c) (node a c') :=
  h.lift (fun z => node a z) fun _ _ => Rot.right a

lemma Tam_slide (p q t : T) : Tam (node (app p q) t) (app p (node q t)) := by
  induction p with
  | nil => exact .refl
  | node a p _ ih => exact ReflTransGen.head (Rot.rot a (app p q) t) (Tam_right a ih)

lemma Tam_iff {s t : T} : Tam s t ↔ Le s t := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact Le_refl t
    | head h _ ih => exact h.le ih
  · intro h
    induction h with
    | nil => exact .refl
    | @node l r p q t _ _ h1 h2 =>
      exact ((Tam_left r h1).trans (Tam_right _ h2)).trans (Tam_slide p q t)

lemma modern_iff {s t : T} : Modern s t ↔ Le s t ∧ Le (node s nil) (node nil t) := by
  simp only [Modern, Tam_iff]

lemma Le_single {l u : T} : Le (node l nil) u ↔ ∃ p q, u = app p (node q nil) ∧ Le l (app p q) := by
  rw [Le_node]
  constructor
  · rintro ⟨p, q, t, rfl, h1, h2⟩
    obtain rfl := Le_nil.1 h2
    exact ⟨p, q, rfl, h1⟩
  · rintro ⟨p, q, rfl, h1⟩
    exact ⟨p, q, nil, rfl, h1, .nil⟩

lemma Le_rise {s t : T} (hs : s ≠ nil) :
    Le (node s nil) (node nil t) ↔ ∃ p q, t = app p (node q nil) ∧ Le s (node nil (app p q)) := by
  rw [Le_single]
  constructor
  · rintro ⟨p, q, h, h1⟩
    cases p with
    | nil =>
      simp only [nil_app, node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd (size_eq_zero.1 (by simpa using h1.size_eq.symm)) hs
    | node a p =>
      simp only [node_app, node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨p, q, rfl, h1⟩
  · rintro ⟨p, q, rfl, h1⟩
    exact ⟨node nil p, q, rfl, h1⟩

lemma modern_nil {t : T} : Modern nil t ↔ t = nil := by
  rw [modern_iff, Le_nil]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, Le_refl _⟩

lemma modern_single {l t : T} :
    Modern (node l nil) t ↔ ∃ p q, t = app p (node q nil) ∧ Modern l (app p q) := by
  rw [modern_iff, Le_single, Le_rise (by simp)]
  constructor
  · rintro ⟨⟨p, q, rfl, h1⟩, p', q', he, h2⟩
    obtain ⟨rfl, rfl⟩ := snoc_inj he
    exact ⟨p, q, rfl, modern_iff.2 ⟨h1, h2⟩⟩
  · rintro ⟨p, q, rfl, h⟩
    rw [modern_iff] at h
    exact ⟨⟨p, q, rfl, h.1⟩, p, q, rfl, h.2⟩

lemma modern_cons {l r t : T} (hr : r ≠ nil) :
    Modern (node l r) t ↔ ∃ x y, t = app x (node nil y) ∧ Modern l x ∧ Modern r y := by
  rw [modern_iff, Le_node, Le_rise (by simp)]
  constructor
  · rintro ⟨⟨p, q, t, rfl, h1, h2⟩, p', q', he, h3⟩
    have ht : t ≠ nil := by
      rintro rfl
      exact hr (size_eq_zero.1 (by simpa using h2.size_eq.symm))
    obtain ⟨p₂, q₂, rfl⟩ := exists_snoc ht
    obtain ⟨rfl, rfl⟩ : app p (node q p₂) = p' ∧ q₂ = q' := snoc_inj (by simpa using he)
    obtain ⟨P, Q, t₃, he, h4, h5⟩ := Le_node.1 h3
    have hs := h5.size_eq
    have hs' := h2.size_eq
    simp only [size_app, size_node, size_nil] at hs'
    have he' : app (node nil p) (node q (app p₂ q₂)) = app P (node Q t₃) := by simpa using he
    rcases app_eq_app he' with ⟨c, rfl, hc⟩ | ⟨c, h0, hp, hc⟩
    · have := congrArg size hc
      cases c with
      | nil => simp at hc; have := congrArg size hc.2; simp at this; omega
      | node a c => simp at hc; have := congrArg size hc.2; simp at this; omega
    · cases c with
      | nil => exact absurd rfl h0
      | node a c =>
        simp only [node_app, node.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        simp only [size_app, size_node] at hs
        obtain rfl : q = nil := size_eq_zero.1 (by omega)
        obtain rfl : c = nil := size_eq_zero.1 (by omega)
        refine ⟨p, _, rfl, modern_iff.2 ⟨by simpa using h1, ?_⟩, modern_iff.2 ⟨h2, ?_⟩⟩
        · exact Le_single.2 ⟨P, Q, hp, h4⟩
        · exact (Le_rise hr).2 ⟨p₂, q₂, rfl, h5⟩
  · rintro ⟨x, y, rfl, h1, h2⟩
    rw [modern_iff] at h1 h2
    obtain ⟨p₂, q₂, rfl, h3⟩ := (Le_rise hr).1 h2.2
    obtain ⟨P, Q, hx, h4⟩ := Le_single.1 h1.2
    refine ⟨⟨x, nil, _, rfl, by simpa using h1.1, h2.1⟩, app x (node nil p₂), q₂, by simp, ?_⟩
    have : node nil (app (app x (node nil p₂)) q₂) =
        app P (node Q (node nil (app p₂ q₂))) := by
      have := congrArg (fun z => app z (node nil (app p₂ q₂))) hx
      simpa using this
    rw [this]
    exact Le.node h4 h3

/-- All `p ++ [q]` with `p ++ q` the given sequence. -/
def cuts : T → Finset T
  | nil => {node nil nil}
  | node a t => insert (node (node a t) nil) ((cuts t).image (node a))

lemma mem_cuts {u t : T} : t ∈ cuts u ↔ ∃ p q, t = app p (node q nil) ∧ app p q = u := by
  induction u generalizing t with
  | nil =>
    simp only [cuts, Finset.mem_singleton, app_eq_nil]
    constructor
    · rintro rfl; exact ⟨nil, nil, rfl, rfl, rfl⟩
    · rintro ⟨p, q, rfl, rfl, rfl⟩; rfl
  | node a s _ ih =>
    simp only [cuts, Finset.mem_insert, Finset.mem_image, ih]
    constructor
    · rintro (rfl | ⟨_, ⟨p, q, rfl, rfl⟩, rfl⟩)
      · exact ⟨nil, _, rfl, rfl⟩
      · exact ⟨node a p, q, rfl, rfl⟩
    · rintro ⟨p, q, rfl, h⟩
      cases p with
      | nil => left; simpa using h
      | node b p =>
        simp only [node_app, node.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨_, ⟨p, q, rfl, rfl⟩, rfl⟩

/-- The maxima of the modern intervals with a given minimum. -/
def mods : T → Finset T
  | nil => {nil}
  | node l nil => (mods l).biUnion cuts
  | node l (node b r) => Finset.image₂ (fun x y => app x (node nil y)) (mods l) (mods (node b r))

lemma mem_mods : ∀ {s t : T}, t ∈ mods s ↔ Modern s t
  | nil, t => by simp [mods, modern_nil]
  | node l nil, t => by
    rw [modern_single]
    simp only [mods, Finset.mem_biUnion, mem_cuts, mem_mods (s := l)]
    constructor
    · rintro ⟨_, h, p, q, rfl, rfl⟩; exact ⟨p, q, rfl, h⟩
    · rintro ⟨p, q, rfl, h⟩; exact ⟨_, h, p, q, rfl, rfl⟩
  | node l (node b r), t => by
    rw [modern_cons (by simp)]
    simp only [mods, Finset.mem_image₂, mem_mods (s := l), mem_mods (s := node b r)]
    constructor
    · rintro ⟨x, h, y, h', rfl⟩; exact ⟨x, y, rfl, h, h'⟩
    · rintro ⟨x, y, rfl, h, h'⟩; exact ⟨x, h, y, h', rfl⟩

lemma Modern.size_eq {s t : T} (h : Modern s t) : size t = size s := (modern_iff.1 h).1.size_eq

end Dexter
