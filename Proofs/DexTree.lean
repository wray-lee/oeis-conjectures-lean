import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Cases

/-!
# The dexter order on plane trees

A Dyck path is encoded by a binary tree: `node a t` is the path `a · 1 · t · 0` (cut before the last
block).  Reading a binary tree along its right branch, `T` is also the type of finite sequences of
elements of `T`; `app` is concatenation of such sequences.
-/

open Relation

namespace Dexter

/-- Binary trees, also read as finite sequences (along the right branch) of trees. -/
inductive T
  | nil : T
  | node : T → T → T
  deriving DecidableEq

open T

/-- Concatenation along the right branch. -/
def app : T → T → T
  | nil, u => u
  | node a t, u => node a (app t u)

/-- Number of (inner) nodes. -/
def size : T → ℕ
  | nil => 0
  | node a t => size a + size t + 1

/-- Number of nodes on the right branch. -/
def len : T → ℕ
  | nil => 0
  | node _ t => len t + 1

@[simp] lemma nil_app (u : T) : app nil u = u := rfl
@[simp] lemma node_app (a t u : T) : app (node a t) u = node a (app t u) := rfl
@[simp] lemma size_nil : size nil = 0 := rfl
@[simp] lemma size_node (a t : T) : size (node a t) = size a + size t + 1 := rfl
@[simp] lemma len_nil : len nil = 0 := rfl
@[simp] lemma len_node (a t : T) : len (node a t) = len t + 1 := rfl

@[simp] lemma app_nil (t : T) : app t nil = t := by
  induction t with
  | nil => rfl
  | node a t _ ih => simp [ih]

@[simp] lemma app_assoc (p q r : T) : app (app p q) r = app p (app q r) := by
  induction p with
  | nil => rfl
  | node a t _ ih => simp [ih]

@[simp] lemma size_app (p q : T) : size (app p q) = size p + size q := by
  induction p with
  | nil => simp
  | node a t _ ih => simp [ih]; omega

@[simp] lemma len_app (p q : T) : len (app p q) = len p + len q := by
  induction p with
  | nil => simp
  | node a t _ ih => simp [ih]; omega

lemma size_eq_zero {t : T} : size t = 0 ↔ t = nil := by cases t <;> simp

lemma app_eq_nil {p q : T} : app p q = nil ↔ p = nil ∧ q = nil := by cases p <;> simp

/-- Two factorisations of the same sequence are comparable. -/
lemma app_eq_app {p q r s : T} (h : app p q = app r s) :
    (∃ c, r = app p c ∧ q = app c s) ∨ (∃ c, c ≠ nil ∧ p = app r c ∧ s = app c q) := by
  induction p generalizing r with
  | nil => exact Or.inl ⟨r, rfl, h⟩
  | node a t _ ih =>
    cases r with
    | nil => exact Or.inr ⟨node a t, by simp, rfl, h.symm⟩
    | node b u =>
      simp only [node_app, node.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases ih h with ⟨c, rfl, hc⟩ | ⟨c, h0, rfl, hc⟩
      · exact Or.inl ⟨c, rfl, hc⟩
      · exact Or.inr ⟨c, h0, rfl, hc⟩

lemma app_inj {p q r s : T} (h : app p q = app r s) (hs : size q = size s) : p = r ∧ q = s := by
  rcases app_eq_app h with ⟨c, rfl, rfl⟩ | ⟨c, h0, rfl, rfl⟩
  · have : c = nil := size_eq_zero.1 (by simp at hs; omega)
    subst this; simp
  · exact absurd (size_eq_zero.1 (by simp at hs; omega)) h0

/-- `p ++ [a]` determines `p` and `a`. -/
lemma snoc_inj {p r a b : T} (h : app p (node a nil) = app r (node b nil)) : p = r ∧ a = b := by
  rcases app_eq_app h with ⟨c, rfl, hc⟩ | ⟨c, h0, rfl, hc⟩
  · cases c with
    | nil => simpa using hc
    | node x y => exact absurd (node.inj hc).2.symm (by simp [app_eq_nil])
  · cases c with
    | nil => exact absurd rfl h0
    | node x y => exact absurd (node.inj hc).2.symm (by simp [app_eq_nil])

lemma exists_snoc {t : T} (h : t ≠ nil) : ∃ p a, t = app p (node a nil) := by
  induction t with
  | nil => exact absurd rfl h
  | node a t _ ih =>
    cases t with
    | nil => exact ⟨nil, a, rfl⟩
    | node b s =>
      obtain ⟨p, c, hp⟩ := ih (by simp)
      exact ⟨node a p, c, by simp [hp]⟩

/-- One dexter move.  `Step true` is a move of a whole path; `Step false` is a move inside a
sequence of paths each of which is followed by a down step when it is the last one. -/
inductive Step : Bool → T → T → Prop
  | top {p : T} (q s : T) : p ≠ nil → Step true (node (app p q) s) (app p (node q s))
  | kid {b : Bool} {a a' : T} (t : T) : Step true a a' → Step b (node a t) (node a' t)
  | tail {b : Bool} (a : T) {t t' : T} : Step false t t' → Step b (node a t) (node a t')

/-- The dexter order. -/
abbrev U : T → T → Prop := ReflTransGen (Step true)
/-- Its componentwise version on sequences. -/
abbrev V : T → T → Prop := ReflTransGen (Step false)

lemma Step.size_eq {b : Bool} {s t : T} (h : Step b s t) : size t = size s := by
  induction h with
  | top q s _ => simp; omega
  | kid t _ ih => simp [ih]
  | tail a _ ih => simp [ih]

lemma Step.app_right {b : Bool} {x y : T} (t : T) (h : Step b x y) :
    Step b (app x t) (app y t) := by
  induction h with
  | top q s hp => simpa using Step.top q (app s t) hp
  | kid s h _ => exact Step.kid _ h
  | tail a _ ih => exact Step.tail a ih

lemma Step.to_true {x y : T} (h : Step false x y) : Step true x y := by
  cases h with
  | kid t h => exact Step.kid t h
  | tail a h => exact Step.tail a h

lemma Step.app_left {x y : T} (t : T) (h : Step false x y) : Step false (app t x) (app t y) := by
  induction t with
  | nil => exact h
  | node a t _ ih => exact Step.tail a ih

lemma U_size {s t : T} (h : U s t) : size t = size s := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [h.size_eq, ih]

lemma V_size {s t : T} (h : V s t) : size t = size s := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [h.size_eq, ih]

lemma V.toU {s t : T} (h : V s t) : U s t := h.lift id fun _ _ => Step.to_true

lemma U_app_right {x y : T} (t : T) (h : U x y) : U (app x t) (app y t) :=
  h.lift (fun z => app z t) fun _ _ => Step.app_right t

lemma V_app_right {x y : T} (t : T) (h : V x y) : V (app x t) (app y t) :=
  h.lift (fun z => app z t) fun _ _ => Step.app_right t

lemma V_app_left {x y : T} (t : T) (h : V x y) : V (app t x) (app t y) :=
  h.lift (fun z => app t z) fun _ _ => Step.app_left t

lemma U_app_left {x y t : T} (h : V x y) : U (app t x) (app t y) :=
  (V_app_left t h).toU

lemma U_kid {a a' : T} (t : T) (h : U a a') : U (node a t) (node a' t) :=
  h.lift (fun z => node z t) fun _ _ => Step.kid t

lemma V_kid {a a' : T} (t : T) (h : U a a') : V (node a t) (node a' t) :=
  h.lift (fun z => node z t) fun _ _ => Step.kid t

lemma V_node {a a' t t' : T} (h : U a a') (h' : V t t') : V (node a t) (node a' t') :=
  (V_kid t h).trans (V_app_left (node a' nil) h')

lemma not_step_nil {b : Bool} {t : T} : ¬ Step b nil t := by
  intro h; cases h

lemma U_nil {t : T} : U nil t ↔ t = nil := by
  refine ⟨fun h => size_eq_zero.1 (by simpa using U_size h), ?_⟩
  rintro rfl; exact .refl

lemma V_nil {t : T} : V nil t ↔ t = nil := by
  refine ⟨fun h => size_eq_zero.1 (by simpa using V_size h), ?_⟩
  rintro rfl; exact .refl

lemma V_node_iff {a t u : T} : V (node a t) u ↔ ∃ a' t', u = node a' t' ∧ U a a' ∧ V t t' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨a, t, rfl, .refl, .refl⟩
    | tail _ h ih =>
      obtain ⟨a', t', rfl, h1, h2⟩ := ih
      cases h with
      | kid _ h => exact ⟨_, _, rfl, h1.tail h, h2⟩
      | tail _ h => exact ⟨_, _, rfl, h1, h2.tail h⟩
  · rintro ⟨a', t', rfl, h1, h2⟩
    exact V_node h1 h2

/-- A componentwise move of a concatenation is a move of one of the factors. -/
lemma step_false_app {y t z : T} (h : Step false (app y t) z) :
    (∃ y', Step false y y' ∧ z = app y' t) ∨ (∃ t', Step false t t' ∧ z = app y t') := by
  induction y generalizing z with
  | nil => exact Or.inr ⟨z, h, rfl⟩
  | node a y _ ih =>
    cases h with
    | kid _ h => exact Or.inl ⟨_, Step.kid y h, rfl⟩
    | tail _ h =>
      rcases ih h with ⟨y', h', rfl⟩ | ⟨t', h', rfl⟩
      · exact Or.inl ⟨_, Step.tail a h', rfl⟩
      · exact Or.inr ⟨_, h', rfl⟩

lemma step_true_app {x t z : T} (hx : x ≠ nil) (h : Step true (app x t) z) :
    (∃ x', Step true x x' ∧ z = app x' t) ∨ (∃ t', Step false t t' ∧ z = app x t') := by
  cases x with
  | nil => exact absurd rfl hx
  | node b y =>
    generalize hw : app (node b y) t = w at h
    cases h with
    | @top p q s hp =>
      simp only [node_app, node.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact Or.inl ⟨_, Step.top q y hp, by simp⟩
    | kid _ h =>
      simp only [node_app, node.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact Or.inl ⟨_, Step.kid y h, rfl⟩
    | tail _ h =>
      simp only [node_app, node.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rcases step_false_app h with ⟨y', h', rfl⟩ | ⟨t', h', rfl⟩
      · exact Or.inl ⟨_, Step.tail b h', rfl⟩
      · exact Or.inr ⟨_, h', rfl⟩

lemma V_app_iff {y t z : T} : V (app y t) z ↔ ∃ y' t', z = app y' t' ∧ V y y' ∧ V t t' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨y, t, rfl, .refl, .refl⟩
    | tail _ h ih =>
      obtain ⟨y', t', rfl, h1, h2⟩ := ih
      rcases step_false_app h with ⟨_, h', rfl⟩ | ⟨_, h', rfl⟩
      · exact ⟨_, _, rfl, h1.tail h', h2⟩
      · exact ⟨_, _, rfl, h1, h2.tail h'⟩
  · rintro ⟨y', t', rfl, h1, h2⟩
    exact (V_app_right t h1).trans (V_app_left y' h2)

lemma ne_nil_of_U {x y : T} (hx : x ≠ nil) (h : U x y) : y ≠ nil := by
  rintro rfl
  exact hx (size_eq_zero.1 (by simpa using (U_size h).symm))

lemma U_app_iff {x t z : T} (hx : x ≠ nil) :
    U (app x t) z ↔ ∃ x' t', z = app x' t' ∧ U x x' ∧ V t t' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨x, t, rfl, .refl, .refl⟩
    | tail _ h ih =>
      obtain ⟨x', t', rfl, h1, h2⟩ := ih
      rcases step_true_app (ne_nil_of_U hx h1) h with ⟨_, h', rfl⟩ | ⟨_, h', rfl⟩
      · exact ⟨_, _, rfl, h1.tail h', h2⟩
      · exact ⟨_, _, rfl, h1, h2.tail h'⟩
  · rintro ⟨x', t', rfl, h1, h2⟩
    exact (U_app_right t h1).trans (V_app_left x' h2).toU

lemma U_node_iff {a t z : T} :
    U (node a t) z ↔ ∃ x' t', z = app x' t' ∧ U (node a nil) x' ∧ V t t' :=
  U_app_iff (x := node a nil) (by simp)

/-- The dexter upper ideal of a path `a · 1 0`. -/
lemma U_single_iff {a u : T} : U (node a nil) u ↔ (∃ a', u = node a' nil ∧ U a a') ∨
    ∃ p q p' q', p ≠ nil ∧ U a (app p q) ∧ U p p' ∧ U q q' ∧ u = app p' (node q' nil) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl ⟨a, rfl, .refl⟩
    | tail _ h ih =>
      rcases ih with ⟨a', rfl, h1⟩ | ⟨p, q, p', q', hp, h1, h2, h3, rfl⟩
      · generalize hw : node a' nil = w at h
        cases h with
        | @top p q s hp =>
          simp only [node.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact Or.inr ⟨p, q, p, q, hp, h1, .refl, .refl, rfl⟩
        | kid _ h =>
          simp only [node.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact Or.inl ⟨_, rfl, h1.tail h⟩
        | tail _ h =>
          simp only [node.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact absurd h not_step_nil
      · rcases step_true_app (ne_nil_of_U hp h2) h with ⟨_, h', rfl⟩ | ⟨t', h', rfl⟩
        · exact Or.inr ⟨p, q, _, q', hp, h1, h2.tail h', h3, rfl⟩
        · cases h' with
          | kid _ h' => exact Or.inr ⟨p, q, p', _, hp, h1, h2, h3.tail h', rfl⟩
          | tail _ h' => exact absurd h' not_step_nil
  · rintro (⟨a', rfl, h⟩ | ⟨p, q, p', q', hp, h1, h2, h3, rfl⟩)
    · exact U_kid nil h
    · refine ((U_kid nil h1).tail (Step.top q nil hp)).trans ?_
      exact (U_app_right _ h2).trans (V_app_left p' (V_kid nil h3)).toU

/-- Left spine contexts. -/
def ctx : List T → T → T
  | [], c => c
  | t :: F, c => ctx F (node c t)

lemma U_ctx {c c' : T} (F : List T) (h : U c c') : U (ctx F c) (ctx F c') := by
  induction F generalizing c c' with
  | nil => exact h
  | cons t F ih => exact ih (U_kid t h)

/-- Pairs reached from `a` by cutting, the right part being plugged into a context. -/
def J (a : T) (F : List T) : Set (T × T) :=
  {x | ∃ p c, p ≠ nil ∧ U a (app p c) ∧ U p x.1 ∧ U (ctx F c) x.2}

lemma J_nil (F : List T) : J nil F = ∅ := by
  ext x
  simp only [J, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, c, hp, h, -⟩
  exact hp (app_eq_nil.1 (U_nil.1 h)).1

/-- Pairs coming from a factorisation `t = x ++ y`. -/
def A (b x t : T) (F : List T) : Set (T × T) :=
  {z | ∃ t₁ t₂, t = app t₁ t₂ ∧ U (node b (app x t₁)) z.1 ∧ U (ctx F t₂) z.2}

/-- The key decomposition. -/
lemma J_node (b t : T) (F : List T) : J (node b t) F = A b nil t F ∪ J b (t :: F) := by
  ext ⟨p', q'⟩
  simp only [J, A, Set.mem_ofPred_eq, Set.mem_union, nil_app]
  constructor
  · rintro ⟨p, c, hp, h, h1, h2⟩
    obtain ⟨x', t', he, hx, ht⟩ := U_node_iff.1 h
    rcases app_eq_app he.symm with ⟨e, rfl, rfl⟩ | ⟨e, h0, rfl, rfl⟩
    · obtain ⟨t₁, t₂, he, h3, h4⟩ : ∃ t₁ t₂, t = app t₁ t₂ ∧ V t₁ e ∧ V t₂ c := by
        clear h h1 h2 he hp hx
        induction e generalizing t with
        | nil => exact ⟨nil, t, rfl, .refl, ht⟩
        | node a e _ ih =>
          cases t with
          | nil => have := V_size ht; simp at this
          | node b t =>
            obtain ⟨a', t', he, h1, h2⟩ := V_node_iff.1 ht
            simp only [node_app, node.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨t₁, t₂, rfl, h3, h4⟩ := ih _ h2
            exact ⟨node b t₁, t₂, rfl, V_node h1 h3, h4⟩
      exact Or.inl ⟨t₁, t₂, he, (U_node_iff.2 ⟨x', e, rfl, hx, h3⟩).trans h1,
        (U_ctx F h4.toU).trans h2⟩
    · right
      rcases U_single_iff.1 hx with ⟨b', hb, -⟩ | ⟨p₁, q₁, p₁', q₁', hp₁, h3, h4, h5, h6⟩
      · cases p with
        | nil => exact absurd rfl hp
        | node a p =>
          simp only [node_app, node.injEq] at hb
          exact absurd (app_eq_nil.1 hb.2).2 h0
      · obtain ⟨e', x, rfl⟩ := exists_snoc h0
        rw [← app_assoc] at h6
        obtain ⟨rfl, rfl⟩ := snoc_inj h6
        refine ⟨p, app e' q₁, hp, ?_, h1, ?_⟩
        · rw [← app_assoc]
          exact h3.trans (U_app_right q₁ h4)
        · refine (U_ctx F ?_).trans h2
          have h7 : V (node q₁ t) (node x t') := V_node h5 ht
          by_cases he : e' = nil
          · subst he; simpa using h7.toU
          · simpa using (ReflTransGen.single (Step.top q₁ t he)).trans (V_app_left e' h7).toU
  · rintro (⟨t₁, t₂, rfl, h1, h2⟩ | ⟨p, c, hp, h, h1, h2⟩)
    · exact ⟨node b t₁, t₂, by simp, .refl, h1, h2⟩
    · exact ⟨p, node c t, hp, (U_kid t h).tail (Step.top c t hp), h1, h2⟩

end Dexter
