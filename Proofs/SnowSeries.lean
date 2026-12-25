import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Counting series over words

Words over the alphabet with one letter "one" and letters "X x", functions from words
to the natural numbers with the convolution product, and the solution of the grammar
"E -> U | U one E", "U -> empty | one | X x | one E one" in terms of Motzkin paths.
-/

namespace Snow

inductive Letter
  | one
  | X (x : List ℕ)

abbrev Wd := List Letter

open Letter

/-- "mp h n" is the number of lattice paths with "n" steps up, level, or down that start at
height "h", end at height "0", and never go below height "0". -/
def mp : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, n + 1 => mp 0 n + mp 1 n
  | h + 1, n + 1 => mp (h + 1) n + mp (h + 2) n + mp h n

def conv : (Wd → ℕ) → (Wd → ℕ) → Wd → ℕ
  | F, G, [] => F [] * G []
  | F, G, x :: w => F [] * G (x :: w) + conv (fun u => F (x :: u)) G w

def eps : Wd → ℕ
  | [] => 1
  | _ :: _ => 0

def consA (G : Wd → ℕ) : Wd → ℕ
  | one :: w => G w
  | _ => 0

def sa : Wd → ℕ := consA eps

theorem conv_zero (G : Wd → ℕ) (w : Wd) : conv (fun _ => 0) G w = 0 := by
  induction w with
  | nil => simp [conv]
  | cons x w ih => simp [conv, ih]

theorem conv_add (F F' G : Wd → ℕ) (w : Wd) :
    conv (fun u => F u + F' u) G w = conv F G w + conv F' G w := by
  induction w generalizing F F' with
  | nil => simp only [conv]; ring
  | cons x w ih =>
    simp only [conv]
    rw [ih (fun u => F (x :: u)) (fun u => F' (x :: u))]; ring

theorem conv_smul (c : ℕ) (F G : Wd → ℕ) (w : Wd) :
    conv (fun u => c * F u) G w = c * conv F G w := by
  induction w generalizing F with
  | nil => simp only [conv]; ring
  | cons x w ih =>
    simp only [conv]
    rw [ih (fun u => F (x :: u))]; ring

theorem conv_eps (G : Wd → ℕ) (w : Wd) : conv eps G w = G w := by
  cases w with
  | nil => simp [conv, eps]
  | cons x w =>
    simp only [conv, eps, one_mul]
    rw [conv_zero]; rfl

theorem conv_assoc (F G H : Wd → ℕ) (w : Wd) :
    conv (conv F G) H w = conv F (conv G H) w := by
  induction w generalizing F with
  | nil => simp only [conv]; ring
  | cons x w ih =>
    simp only [conv]
    rw [conv_add (fun u => F [] * G (x :: u)) (conv (fun u => F (x :: u)) G),
      conv_smul (F []) (fun u => G (x :: u)), ih]
    ring

theorem conv_consA (F G : Wd → ℕ) (w : Wd) : conv (consA F) G w = consA (conv F G) w := by
  cases w with
  | nil => simp [conv, consA]
  | cons x w =>
    cases x with
    | one => simp [conv, consA]
    | X x => simp only [conv, consA, conv_zero]; simp

theorem conv_sa (G : Wd → ℕ) : conv sa G = consA G := by
  funext w
  rw [sa, conv_consA]
  congr 1
  funext u
  exact conv_eps G u

/-- The equations of the grammar. -/
structure Gr (U Z E J : Wd → ℕ) (wt : List ℕ → ℕ) : Prop where
  hE : E = conv U Z
  hU0 : U [] = 1
  hU1 : ∀ v, U (one :: v) = J v
  hUX : ∀ x v, U (X x :: v) = wt x * eps v
  hJ : J = fun v => eps v + conv E sa v
  hZ : Z = fun v => eps v + consA E v

def YY (Z J : Wd → ℕ) : ℕ → Wd → ℕ
  | 0 => Z
  | h + 1 => consA (conv J (YY Z J h))

def AA (E Z J : Wd → ℕ) : ℕ → Wd → ℕ
  | 0 => E
  | h + 1 => conv J (YY Z J h)

section
variable {U Z E J : Wd → ℕ} {wt : List ℕ → ℕ}

theorem Gr.Z0 (g : Gr U Z E J wt) : Z [] = 1 := by rw [g.hZ]; rfl
theorem Gr.Z1 (g : Gr U Z E J wt) (w : Wd) : Z (one :: w) = E w := by
  rw [g.hZ]; simp [eps, consA]
theorem Gr.ZX (g : Gr U Z E J wt) (x : List ℕ) (w : Wd) : Z (X x :: w) = 0 := by
  rw [g.hZ]; rfl
theorem Gr.E0 (g : Gr U Z E J wt) : E [] = 1 := by
  rw [g.hE]; simp [conv, g.hU0, g.Z0]
theorem Gr.J0 (g : Gr U Z E J wt) : J [] = 1 := by
  rw [g.hJ]; simp [conv, eps, sa, consA]

theorem Gr.E1 (g : Gr U Z E J wt) (w : Wd) : E (one :: w) = E w + conv J Z w := by
  have h : E (one :: w) = conv U Z (one :: w) := congrFun g.hE _
  rw [h, conv, g.hU0, g.Z1, one_mul]
  congr 2
  funext v; exact g.hU1 v

theorem Gr.EX (g : Gr U Z E J wt) (x : List ℕ) (w : Wd) : E (X x :: w) = wt x * Z w := by
  have h : E (X x :: w) = conv U Z (X x :: w) := congrFun g.hE _
  have h2 : (fun u => U (X x :: u)) = fun u => wt x * eps u := by
    funext v; exact g.hUX x v
  rw [h, conv, g.ZX, h2, conv_smul, conv_eps]; ring

theorem Gr.Y0 (g : Gr U Z E J wt) (h : ℕ) : YY Z J h [] = mp h 0 := by
  cases h with
  | zero => simp [YY, mp, g.Z0]
  | succ h => simp [YY, mp, consA]

theorem Gr.Y1 (g : Gr U Z E J wt) (h : ℕ) (w : Wd) : YY Z J h (one :: w) = AA E Z J h w := by
  cases h with
  | zero => exact g.Z1 w
  | succ h => rfl

theorem Gr.YX (g : Gr U Z E J wt) (h : ℕ) (x : List ℕ) (w : Wd) : YY Z J h (X x :: w) = 0 := by
  cases h with
  | zero => exact g.ZX x w
  | succ h => rfl

/-- Z one G = one J G. -/
theorem Gr.key (g : Gr U Z E J wt) (G : Wd → ℕ) : conv Z (consA G) = consA (conv J G) := by
  funext w
  have h1 : conv Z (consA G) w = consA G w + consA (conv E (consA G)) w := by
    rw [g.hZ, conv_add eps (consA E), conv_eps, conv_consA]
  have h2 : conv J G = fun u => G u + conv E (consA G) u := by
    funext u
    rw [g.hJ, conv_add eps (conv E sa), conv_eps, conv_assoc, conv_sa]
  rw [h1, h2]
  rcases w with _ | ⟨x, w⟩
  · rfl
  · cases x <;> rfl

theorem Gr.A0 (g : Gr U Z E J wt) (h : ℕ) : AA E Z J h [] = mp h 1 := by
  rcases h with _ | _ | h
  · simp [AA, mp, g.E0]
  · simp [AA, conv, mp, g.J0, g.Y0]
  · simp [AA, conv, mp, g.J0, g.Y0]

theorem Gr.A1 (g : Gr U Z E J wt) (h : ℕ) (w : Wd) :
    AA E Z J (h + 1) (one :: w) = AA E Z J (h + 1) w + AA E Z J (h + 2) w + AA E Z J h w := by
  have hd : (fun u => J (one :: u)) = fun u => J u + conv (conv J Z) sa u := by
    funext u
    have h1 : J (one :: u) = eps (one :: u) + conv E sa (one :: u) := congrFun g.hJ _
    have h2 : J u = eps u + conv E sa u := congrFun g.hJ _
    have h3 : (fun u => E (one :: u)) = fun u => E u + conv J Z u := by
      funext v; exact g.E1 v
    rw [h1, h2, conv, h3, conv_add E (conv J Z), g.E0]
    simp only [eps, sa, consA]; ring
  have h4 : AA E Z J (h + 1) (one :: w)
      = J [] * YY Z J h (one :: w) + conv (fun u => J (one :: u)) (YY Z J h) w := rfl
  rw [h4, hd, conv_add J (conv (conv J Z) sa), conv_assoc, conv_sa, conv_assoc, g.key, g.J0, g.Y1]
  simp only [AA, YY]; ring

theorem Gr.AX (g : Gr U Z E J wt) (h : ℕ) (x : List ℕ) (w : Wd) :
    AA E Z J h (X x :: w) = wt x * YY Z J h w := by
  cases h with
  | zero => exact g.EX x w
  | succ h =>
    have hd : (fun u => J (X x :: u)) = fun u => wt x * conv Z sa u := by
      funext u
      have h1 : J (X x :: u) = eps (X x :: u) + conv E sa (X x :: u) := congrFun g.hJ _
      have h3 : (fun u => E (X x :: u)) = fun u => wt x * Z u := by
        funext v; exact g.EX x v
      rw [h1, conv, h3, conv_smul]
      simp [eps, sa, consA]
    have h4 : AA E Z J (h + 1) (X x :: w)
        = J [] * YY Z J h (X x :: w) + conv (fun u => J (X x :: u)) (YY Z J h) w := rfl
    rw [h4, hd, conv_smul, conv_assoc, conv_sa, g.key, g.YX]
    simp [YY]

end

/-- The product of the weights of the letters "X x". -/
def wprod (wt : List ℕ → ℕ) : Wd → ℕ
  | [] => 1
  | one :: w => wprod wt w
  | X x :: w => wt x * wprod wt w

/-- The number of letters "X x". -/
def numX : Wd → ℕ
  | [] => 0
  | one :: w => numX w
  | X _ :: w => numX w + 1

theorem Gr.closed {U Z E J : Wd → ℕ} {wt : List ℕ → ℕ} (g : Gr U Z E J wt) : ∀ w : Wd,
    (∃ n, n + 2 * numX w = w.length + 1 ∧ ∀ h, AA E Z J h w = wprod wt w * mp h n) ∨
      ∀ h, AA E Z J h w = 0
  | [] => Or.inl ⟨1, rfl, fun h => by rw [g.A0, wprod, one_mul]⟩
  | one :: w => by
    rcases g.closed w with ⟨n, hn, H⟩ | H
    · refine Or.inl ⟨n + 1, by simp only [numX, List.length_cons]; omega, fun h => ?_⟩
      cases h with
      | zero =>
        have := g.E1 w
        have h0 : E w = wprod wt w * mp 0 n := H 0
        have h1 : conv J Z w = wprod wt w * mp 1 n := H 1
        change E (one :: w) = _
        rw [this, h0, h1, wprod, mp]; ring
      | succ h => rw [g.A1, H, H, H, wprod, mp]; ring
    · refine Or.inr fun h => ?_
      cases h with
      | zero =>
        have h0 : E w = 0 := H 0
        have h1 : conv J Z w = 0 := H 1
        change E (one :: w) = _
        rw [g.E1 w, h0, h1]
      | succ h => rw [g.A1, H, H, H]
  | [X x] => Or.inl ⟨0, rfl, fun h => by rw [g.AX, g.Y0]; simp [wprod]⟩
  | X x :: one :: w => by
    rcases g.closed w with ⟨n, hn, H⟩ | H
    · refine Or.inl ⟨n, by simp only [numX, List.length_cons]; omega, fun h => ?_⟩
      rw [g.AX, g.Y1, H]; simp only [wprod]; ring
    · exact Or.inr fun h => by rw [g.AX, g.Y1, H, mul_zero]
  | X x :: X y :: w => Or.inr fun h => by rw [g.AX, g.YX, mul_zero]

/-! ### Counting fibers -/

noncomputable def cnt {C : Type} (S : Set C) (f : C → Wd) (w : Wd) : ℕ :=
  {c | c ∈ S ∧ f c = w}.ncard

theorem cnt_prod {C D : Type} (S : Set C) (S' : Set D) (f : C → Wd) (g : D → Wd)
    (hS : ∀ w, {c | c ∈ S ∧ f c = w}.Finite) (hS' : ∀ w, {d | d ∈ S' ∧ g d = w}.Finite)
    (w : Wd) :
    {p : C × D | p.1 ∈ S ∧ p.2 ∈ S' ∧ f p.1 ++ g p.2 = w}.Finite ∧
      {p : C × D | p.1 ∈ S ∧ p.2 ∈ S' ∧ f p.1 ++ g p.2 = w}.ncard
        = conv (cnt S f) (cnt S' g) w := by
  induction w generalizing S f with
  | nil =>
    have h : {p : C × D | p.1 ∈ S ∧ p.2 ∈ S' ∧ f p.1 ++ g p.2 = []}
        = {c | c ∈ S ∧ f c = []} ×ˢ {d | d ∈ S' ∧ g d = []} := by
      ext ⟨c, d⟩
      simp only [Set.mem_setOf_eq, Set.mem_prod, List.append_eq_nil_iff]
      tauto
    rw [h]
    exact ⟨(hS _).prod (hS' _), by rw [Set.ncard_prod]; rfl⟩
  | cons x w ih =>
    let S1 : Set C := {c | c ∈ S ∧ ∃ u, f c = x :: u}
    have e1 : ∀ v, {c | c ∈ S1 ∧ (f c).tail = v} = {c | c ∈ S ∧ f c = x :: v} := by
      intro v
      ext c
      constructor
      · rintro ⟨⟨h1, u, h2⟩, h3⟩
        rw [h2] at h3
        exact ⟨h1, by rw [h2]; simpa using h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, v, h2⟩, by rw [h2]; rfl⟩
    obtain ⟨i1, i2⟩ := ih S1 (fun c => (f c).tail) (fun v => by rw [e1]; exact hS _)
    have e2 : cnt S1 (fun c => (f c).tail) = fun v => cnt S f (x :: v) := by
      funext v
      unfold cnt
      rw [e1]
    have h : {p : C × D | p.1 ∈ S ∧ p.2 ∈ S' ∧ f p.1 ++ g p.2 = x :: w}
        = {c | c ∈ S ∧ f c = []} ×ˢ {d | d ∈ S' ∧ g d = x :: w}
          ∪ {p : C × D | p.1 ∈ S1 ∧ p.2 ∈ S' ∧ (f p.1).tail ++ g p.2 = w} := by
      ext ⟨c, d⟩
      simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_union, S1]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases hc : f c with _ | ⟨y, u⟩
        · rw [hc] at h3
          exact Or.inl ⟨⟨h1, rfl⟩, h2, by simpa using h3⟩
        · rw [hc] at h3
          simp only [List.cons_append, List.cons.injEq] at h3
          exact Or.inr ⟨⟨h1, u, by rw [h3.1]⟩, h2, by simpa using h3.2⟩
      · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, u, h2⟩, h3, h4⟩)
        · exact ⟨h1, h3, by rw [h2, h4]; rfl⟩
        · rw [h2] at h4 ⊢
          exact ⟨h1, h3, by simpa using h4⟩
    have hdis : Disjoint ({c | c ∈ S ∧ f c = []} ×ˢ {d | d ∈ S' ∧ g d = x :: w})
        {p : C × D | p.1 ∈ S1 ∧ p.2 ∈ S' ∧ (f p.1).tail ++ g p.2 = w} := by
      rw [Set.disjoint_left]
      rintro ⟨c, d⟩ ⟨⟨_, h2⟩, _⟩ ⟨⟨_, u, h3⟩, _⟩
      simp only at h2 h3
      rw [h2] at h3
      cases h3
    have hf1 := (hS []).prod (hS' (x :: w))
    rw [h]
    refine ⟨hf1.union i1, ?_⟩
    rw [Set.ncard_union_eq hdis hf1 i1, i2, e2, Set.ncard_prod]
    rfl

end Snow
