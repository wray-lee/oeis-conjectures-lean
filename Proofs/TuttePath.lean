import Proofs.TutteWord

/-!
# Paths of the Tutte polytope and their words

After an affine change of coordinates the points of the Tutte polytope are the sequences `u` with
`u 0 > 0`, `u (i+1) ≤ a * u i + c * u j` for `j ≤ i < n` and `0 ≤ u n`, where `a > 1` and
`c > 0`. The set of tight constraints of such a sequence is encoded by an accepted word.
-/

namespace TutteFaces

open Ltr Set

/-- The indices up to `i` where `u` attains its running minimum, after one letter. -/
def nxt (i : ℕ) (b : Set ℕ) : Ltr → Set ℕ
  | T => b
  | N => b
  | E => insert (i + 1) b
  | L => {i + 1}

/-- The pairs `(l+1, j)` that are tight for the word `w` read from time `i` with minimum set `b`. -/
def D : ℕ → Set ℕ → List Ltr → Set (ℕ × ℕ)
  | _, _, [] => ∅
  | i, b, x :: w => {p | x = T ∧ p.1 = i + 1 ∧ p.2 ∈ b} ∪ D (i + 1) (nxt i b x) w

theorem D_fst : ∀ {w : List Ltr} {i : ℕ} {b : Set ℕ} {p : ℕ × ℕ},
    p ∈ D i b w → i + 1 ≤ p.1 ∧ p.1 ≤ i + w.length
  | [], _, _, _, h => h.elim
  | x :: w, i, b, p, h => by
    rcases h with ⟨-, h, -⟩ | h
    · simp only [List.length_cons]; omega
    · have := D_fst h
      simp only [List.length_cons]; omega

/-- If the running minimum is never used, the word does not see it. -/
theorem D_indep : ∀ {w : List Ltr} {i : ℕ} {b b' : Set ℕ}, acc w false → ¬ acc w true →
    D i b w = D i b' w
  | [], _, _, _, _, _ => rfl
  | T :: _, _, _, _, h, h' => (h' h).elim
  | N :: w, i, b, b', h, h' => by
    have := D_indep (w := w) (i := i + 1) (b := b) (b' := b') h h'
    simp only [D, nxt, this, reduceCtorEq, false_and]
  | E :: _, _, _, _, h, h' => (h' h).elim
  | L :: w, i, b, b', _, _ => by
    simp only [D, nxt, reduceCtorEq, false_and]

theorem D_cons {x x' : Ltr} {w w' : List Ltr} {i : ℕ} {b b' : Set ℕ}
    (h : D i b (x :: w) = D i b' (x' :: w')) :
    (∀ j, (x = T ∧ j ∈ b) ↔ (x' = T ∧ j ∈ b')) ∧
      D (i + 1) (nxt i b x) w = D (i + 1) (nxt i b' x') w' := by
  have key : ∀ (x : Ltr) (w : List Ltr) (b : Set ℕ) (p : ℕ × ℕ),
      (p.1 = i + 1 → (p ∈ D i b (x :: w) ↔ x = T ∧ p.2 ∈ b)) ∧
      (p.1 ≠ i + 1 → (p ∈ D i b (x :: w) ↔ p ∈ D (i + 1) (nxt i b x) w)) := by
    intro x w b p
    constructor
    · intro hp
      constructor
      · rintro (⟨h1, -, h2⟩ | h1)
        · exact ⟨h1, h2⟩
        · have := D_fst h1; omega
      · exact fun h1 => Or.inl ⟨h1.1, hp, h1.2⟩
    · intro hp
      constructor
      · rintro (⟨-, h1, -⟩ | h1)
        · exact (hp h1).elim
        · exact h1
      · exact Or.inr
  constructor
  · intro j
    rw [← (key x w b (i + 1, j)).1 rfl, ← (key x' w' b' (i + 1, j)).1 rfl, h]
  · ext p
    by_cases hp : p.1 = i + 1
    · constructor <;> intro h1 <;> have := D_fst h1 <;> omega
    · rw [← (key x w b p).2 hp, ← (key x' w' b' p).2 hp, h]

theorem nxt_nonempty {i : ℕ} {b : Set ℕ} (hb : b.Nonempty) (x : Ltr) : (nxt i b x).Nonempty := by
  cases x
  · exact hb
  · exact hb
  · exact ⟨i + 1, Or.inl rfl⟩
  · exact ⟨i + 1, rfl⟩

theorem nxt_le {i : ℕ} {b : Set ℕ} (hb : ∀ j ∈ b, j ≤ i) (x : Ltr) :
    ∀ j ∈ nxt i b x, j ≤ i + 1 := by
  cases x
  · exact fun j hj => (hb j hj).trans (Nat.le_succ i)
  · exact fun j hj => (hb j hj).trans (Nat.le_succ i)
  · rintro j (rfl | hj)
    · exact le_rfl
    · exact (hb j hj).trans (Nat.le_succ i)
  · rintro j rfl
    exact le_rfl

/-- A word that uses the running minimum determines it. -/
theorem D_min : ∀ {v w : List Ltr} {i : ℕ} {b b' : Set ℕ}, acc v true → acc w false →
    v.length = w.length → b.Nonempty → b'.Nonempty → (∀ j ∈ b, j ≤ i) → (∀ j ∈ b', j ≤ i) →
    D i b v = D i b' w → b = b'
  | [], _, _, _, _, h, _, _, _, _, _, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | x :: v, y :: w, i, b, b', hv, hw, hlen, hb, hb', hi, hi', h => by
    have hlen' : v.length = w.length := by simpa using hlen
    obtain ⟨h1, h2⟩ := D_cons h
    have hn : i + 1 ∉ b := fun h => by have := hi _ h; omega
    have hn' : i + 1 ∉ b' := fun h => by have := hi' _ h; omega
    have ih : acc v true → acc w false → nxt i b x = nxt i b' y := fun a1 a2 =>
      D_min a1 a2 hlen' (nxt_nonempty hb x) (nxt_nonempty hb' y) (nxt_le hi x) (nxt_le hi' y) h2
    obtain ⟨j, hj⟩ := hb
    obtain ⟨j', hj'⟩ := hb'
    have hL : ∀ {z : Set ℕ}, j ∈ z → z = {i + 1} → False := by
      rintro z hz rfl
      have := hi j hj
      have : j = i + 1 := hz
      omega
    cases x with
    | T =>
      cases y with
      | T => ext k; simpa using h1 k
      | _ => have := (h1 j).1 ⟨rfl, hj⟩; simp at this
    | N =>
      cases y with
      | T => have := (h1 j').2 ⟨rfl, hj'⟩; simp at this
      | N => exact ih hv hw
      | E =>
        have := ih hv (acc_false (s := true) hw)
        exact (hn (this ▸ Or.inl rfl : i + 1 ∈ nxt i b N)).elim
      | L => exact (hL hj (ih hv (acc_false hw.2))).elim
    | E =>
      cases y with
      | T => have := (h1 j').2 ⟨rfl, hj'⟩; simp at this
      | N =>
        have := ih hv hw
        exact (hn' (this ▸ Or.inl rfl : i + 1 ∈ nxt i b' N)).elim
      | E =>
        have := ih hv (acc_false (s := true) hw)
        ext k
        have hk : k ∈ nxt i b E ↔ k ∈ nxt i b' E := by rw [this]
        change (k = i + 1 ∨ k ∈ b) ↔ (k = i + 1 ∨ k ∈ b') at hk
        constructor
        · intro hkb
          rcases hk.1 (Or.inr hkb) with rfl | h3
          · exact (hn hkb).elim
          · exact h3
        · intro hkb
          rcases hk.2 (Or.inr hkb) with rfl | h3
          · exact (hn' hkb).elim
          · exact h3
      | L => exact (hL (Or.inr hj : j ∈ nxt i b E) (ih hv (acc_false hw.2))).elim
    | L => exact absurd hv.1 (by decide)

theorem D_inj : ∀ {v w : List Ltr} {i : ℕ} {b : Set ℕ}, acc v false → acc w false →
    v.length = w.length → b.Nonempty → (∀ j ∈ b, j ≤ i) → D i b v = D i b w → v = w
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _, _ => by simp at h
  | x :: v, y :: w, i, b, hv, hw, hlen, hb, hi, h => by
    have hlen' : v.length = w.length := by simpa using hlen
    obtain ⟨h1, h2⟩ := D_cons h
    have hv' : acc v false := by
      cases x
      · exact hv
      · exact hv
      · exact acc_false (s := true) hv
      · exact acc_false hv.2
    have hw' : acc w false := by
      cases y
      · exact hw
      · exact hw
      · exact acc_false (s := true) hw
      · exact acc_false hw.2
    have hn : i + 1 ∉ b := fun h => by have := hi _ h; omega
    obtain ⟨j, hj⟩ := hb
    have same : x = y → x :: v = y :: w := by
      rintro rfl
      rw [D_inj hv' hw' hlen' (nxt_nonempty ⟨j, hj⟩ x) (nxt_le hi x) h2]
    have m1 : acc v true → nxt i b x = nxt i b y := fun a =>
      D_min a hw' hlen' (nxt_nonempty ⟨j, hj⟩ x) (nxt_nonempty ⟨j, hj⟩ y)
        (nxt_le hi x) (nxt_le hi y) h2
    have m2 : acc w true → nxt i b y = nxt i b x := fun a =>
      D_min a hv' hlen'.symm (nxt_nonempty ⟨j, hj⟩ y) (nxt_nonempty ⟨j, hj⟩ x)
        (nxt_le hi y) (nxt_le hi x) h2.symm
    have nE : b ≠ insert (i + 1) b := fun e => hn (e ▸ Or.inl rfl)
    have nL : b ≠ {i + 1} := fun e => hn (e ▸ rfl)
    have EL : insert (i + 1) b ≠ {i + 1} := fun e => by
      have : j ∈ ({i + 1} : Set ℕ) := e ▸ Or.inr hj
      have h3 : j = i + 1 := this
      exact hn (h3 ▸ hj)
    cases x <;> cases y
    case T.T => exact same rfl
    case N.N => exact same rfl
    case E.E => exact same rfl
    case L.L => exact same rfl
    case T.N => have := (h1 j).1 ⟨rfl, hj⟩; simp at this
    case T.E => have := (h1 j).1 ⟨rfl, hj⟩; simp at this
    case T.L => have := (h1 j).1 ⟨rfl, hj⟩; simp at this
    case N.T => have := (h1 j).2 ⟨rfl, hj⟩; simp at this
    case E.T => have := (h1 j).2 ⟨rfl, hj⟩; simp at this
    case L.T => have := (h1 j).2 ⟨rfl, hj⟩; simp at this
    case N.E => exact (nE (m2 hw).symm).elim
    case N.L => exact (nL (m2 hw.2).symm).elim
    case E.N => exact (nE (m1 hv).symm).elim
    case E.L => exact (EL (m1 hv)).elim
    case L.N => exact (nL (m1 hv.2).symm).elim
    case L.E => exact (EL (m1 hv.2).symm).elim

section Paths

variable (a c : ℝ)

/-- The indices up to `i` where `u` attains its minimum. -/
def am (u : ℕ → ℝ) (i : ℕ) : Set ℕ := {j | j ≤ i ∧ ∀ l ≤ i, u j ≤ u l}

/-- The tight pairs of `u` between the times `i` and `i + r`. -/
def S (u : ℕ → ℝ) (i r : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ l, i ≤ l ∧ l < i + r ∧ ∃ j ≤ l, p = (l + 1, j) ∧ u (l + 1) = a * u l + c * u j}

/-- The step of `u` at time `i` is described by the letter. -/
def St (u : ℕ → ℝ) (i : ℕ) : Ltr → Prop
  | T => ∃ j ∈ am u i, u (i + 1) = a * u i + c * u j
  | N => ∃ j ∈ am u i, u j < u (i + 1) ∧ u (i + 1) < a * u i + c * u j
  | E => ∃ j ∈ am u i, u (i + 1) = u j
  | L => ∃ j ∈ am u i, u (i + 1) < u j

variable {a c}

theorem am_nonempty (u : ℕ → ℝ) (i : ℕ) : (am u i).Nonempty := by
  obtain ⟨j, hj, h⟩ := Finset.exists_min_image (Finset.range (i + 1)) u ⟨0, by simp⟩
  exact ⟨j, by simpa [Nat.lt_succ_iff] using hj,
    fun l hl => h l (by simpa [Nat.lt_succ_iff] using hl)⟩

theorem am_le {u : ℕ → ℝ} {i : ℕ} : ∀ j ∈ am u i, j ≤ i := fun _ h => h.1

theorem am_congr {u v : ℕ → ℝ} {i : ℕ} (h : ∀ l ≤ i, u l = v l) : am u i = am v i := by
  ext j
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l hl => by rw [← h j h1, ← h l hl]; exact h2 l hl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun l hl => by rw [h j h1, h l hl]; exact h2 l hl⟩

theorem S_succ (u : ℕ → ℝ) (i r : ℕ) : S a c u i (r + 1) =
    {p | ∃ j ≤ i, p = (i + 1, j) ∧ u (i + 1) = a * u i + c * u j} ∪ S a c u (i + 1) r := by
  ext p
  constructor
  · rintro ⟨l, h1, h2, j, hj, rfl, h3⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact Or.inl ⟨j, hj, rfl, h3⟩
    · exact Or.inr ⟨l, h1, by omega, j, hj, rfl, h3⟩
  · rintro (⟨j, hj, rfl, h3⟩ | ⟨l, h1, h2, j, hj, rfl, h3⟩)
    · exact ⟨i, le_rfl, by omega, j, hj, rfl, h3⟩
    · exact ⟨l, by omega, by omega, j, hj, rfl, h3⟩

variable (ha : 1 < a) (hc : 0 < c)
include ha hc

theorem lt_bound {u : ℕ → ℝ} {i j : ℕ} (hu : ∀ l ≤ i, 0 < u l) (hj : j ∈ am u i) :
    u j < a * u i + c * u j := by
  have h1 := hj.2 i le_rfl
  have h2 := hu i le_rfl
  have h3 := mul_pos hc (hu j hj.1)
  nlinarith

omit ha hc in
theorem St_total {u : ℕ → ℝ} {i : ℕ} (hf : ∀ j ≤ i, u (i + 1) ≤ a * u i + c * u j) :
    ∃ x, St a c u i x := by
  obtain ⟨j, hj⟩ := am_nonempty u i
  rcases (hf j hj.1).eq_or_lt with h | h
  · exact ⟨T, j, hj, h⟩
  · rcases lt_trichotomy (u (i + 1)) (u j) with h1 | h1 | h1
    · exact ⟨L, j, hj, h1⟩
    · exact ⟨E, j, hj, h1⟩
    · exact ⟨N, j, hj, h1, h⟩

theorem St_feas {u : ℕ → ℝ} {i : ℕ} (hu : ∀ l ≤ i, 0 < u l) {x : Ltr} (h : St a c u i x) :
    ∀ j ≤ i, u (i + 1) ≤ a * u i + c * u j := by
  have key : ∀ k ∈ am u i, u (i + 1) ≤ a * u i + c * u k →
      ∀ j ≤ i, u (i + 1) ≤ a * u i + c * u j := by
    intro k hk h1 j hj
    have := mul_le_mul_of_nonneg_left (hk.2 j hj) hc.le
    linarith
  cases x <;> obtain ⟨k, hk, h⟩ := h
  · exact key k hk h.le
  · exact key k hk h.2.le
  · exact key k hk (h ▸ (lt_bound ha hc hu hk).le)
  · exact key k hk (h.trans (lt_bound ha hc hu hk)).le

theorem am_succ {u : ℕ → ℝ} {i : ℕ} (hu : ∀ l ≤ i, 0 < u l) {x : Ltr} (h : St a c u i x) :
    am u (i + 1) = nxt i (am u i) x := by
  have big : ∀ k ∈ am u i, u k < u (i + 1) → am u (i + 1) = am u i := by
    intro k hk hlt
    ext j
    constructor
    · rintro ⟨h1, h2⟩
      have : j ≠ i + 1 := by
        rintro rfl
        exact absurd (h2 k (hk.1.trans (Nat.le_succ i))) (not_le.2 hlt)
      exact ⟨by omega, fun l hl => h2 l (by omega)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, fun l hl => ?_⟩
      rcases Nat.le_succ_iff.1 hl with hl | rfl
      · exact h2 l hl
      · exact (h2 k hk.1).trans hlt.le
  cases x <;> obtain ⟨k, hk, h⟩ := h
  · exact big k hk (h ▸ lt_bound ha hc hu hk)
  · exact big k hk h.1
  · ext j
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.le_succ_iff.1 h1 with h1 | rfl
      · exact Or.inr ⟨h1, fun l hl => h2 l (by omega)⟩
      · exact Or.inl rfl
    · intro hj
      have e : j ≤ i + 1 ∧ u j = u k := by
        rcases hj with rfl | hj
        · exact ⟨le_rfl, h⟩
        · exact ⟨hj.1.trans (Nat.le_succ i), le_antisymm (hj.2 k hk.1) (hk.2 j hj.1)⟩
      refine ⟨e.1, fun l hl => ?_⟩
      rw [e.2]
      rcases Nat.le_succ_iff.1 hl with hl | rfl
      · exact hk.2 l hl
      · exact h.ge
  · ext j
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.le_succ_iff.1 h1 with h1 | rfl
      · have h3 := h2 (i + 1) le_rfl
        have h4 := hk.2 j h1
        linarith
      · rfl
    · rintro rfl
      refine ⟨le_rfl, fun l hl => ?_⟩
      rcases Nat.le_succ_iff.1 hl with hl | rfl
      · exact h.le.trans (hk.2 l hl)
      · exact le_rfl

theorem St_tight {u : ℕ → ℝ} {i : ℕ} (hu : ∀ l ≤ i, 0 < u l) {x : Ltr} (h : St a c u i x) :
    {p : ℕ × ℕ | ∃ j ≤ i, p = (i + 1, j) ∧ u (i + 1) = a * u i + c * u j} =
      {p | x = T ∧ p.1 = i + 1 ∧ p.2 ∈ am u i} := by
  have no : ∀ k ∈ am u i, u (i + 1) < a * u i + c * u k →
      ∀ j ≤ i, u (i + 1) ≠ a * u i + c * u j := by
    intro k hk h1 j hj
    have := mul_le_mul_of_nonneg_left (hk.2 j hj) hc.le
    exact (h1.trans_le (by linarith)).ne
  have emp : (∀ j ≤ i, u (i + 1) ≠ a * u i + c * u j) → x ≠ T →
      {p : ℕ × ℕ | ∃ j ≤ i, p = (i + 1, j) ∧ u (i + 1) = a * u i + c * u j} =
        {p | x = T ∧ p.1 = i + 1 ∧ p.2 ∈ am u i} := by
    intro h1 h2
    ext p
    constructor
    · rintro ⟨j, hj, -, h3⟩
      exact (h1 j hj h3).elim
    · rintro ⟨h3, -⟩
      exact (h2 h3).elim
  cases x <;> obtain ⟨k, hk, h⟩ := h
  · ext p
    constructor
    · rintro ⟨j, hj, rfl, h3⟩
      have e : u j = u k := mul_left_cancel₀ hc.ne' (by linarith)
      exact ⟨rfl, rfl, hj, fun l hl => e ▸ hk.2 l hl⟩
    · rintro ⟨-, h1, h2⟩
      refine ⟨p.2, h2.1, Prod.ext h1 rfl, ?_⟩
      rw [h, le_antisymm (hk.2 p.2 h2.1) (h2.2 k hk.1)]
  · exact emp (no k hk h.2) (by decide)
  · exact emp (no k hk (h.trans_lt (lt_bound ha hc hu hk))) (by decide)
  · exact emp (no k hk (h.trans (lt_bound ha hc hu hk))) (by decide)

/-- Every positive path has an accepted word. -/
theorem exists_word (u : ℕ → ℝ) : ∀ r i : ℕ, (∀ l ≤ i + r, 0 < u l) →
    (∀ l, i ≤ l → l < i + r → ∀ j ≤ l, u (l + 1) ≤ a * u l + c * u j) →
    ∃ w, w.length = r ∧ acc w false ∧ D i (am u i) w = S a c u i r
  | 0, i, _, _ => ⟨[], rfl, rfl, by
      ext p
      constructor
      · exact fun h => h.elim
      · rintro ⟨l, h1, h2, -⟩
        omega⟩
  | r + 1, i, hu, hf => by
    have hu' : ∀ l ≤ i, 0 < u l := fun l hl => hu l (by omega)
    obtain ⟨x, hx⟩ := St_total (hf i le_rfl (by omega))
    obtain ⟨w, h1, h2, h3⟩ := exists_word u r (i + 1) (fun l hl => hu l (by omega))
      (fun l h1 h2 => hf l (by omega) (by omega))
    rw [am_succ ha hc hu' hx] at h3
    have fin : ∀ y : Ltr, (y = T ↔ x = T) → D (i + 1) (nxt i (am u i) y) w = S a c u (i + 1) r →
        D i (am u i) (y :: w) = S a c u i (r + 1) := by
      intro y hy h4
      rw [S_succ, St_tight ha hc hu' hx, D, h4]
      simp only [hy]
    by_cases ht : acc w true
    · refine ⟨x :: w, by simp [h1], ?_, fin x Iff.rfl h3⟩
      cases x
      · exact h2
      · exact h2
      · exact ht
      · exact ⟨rfl, ht⟩
    · by_cases hxT : x = T
      · subst hxT
        exact ⟨T :: w, by simp [h1], h2, fin T Iff.rfl h3⟩
      · refine ⟨N :: w, by simp [h1], h2, fin N (by simp [hxT]) ?_⟩
        rw [← h3]
        exact D_indep h2 ht

/-- Every word is realised by a positive path. -/
theorem exists_path : ∀ (w : List Ltr) (i : ℕ) (u : ℕ → ℝ), (∀ l ≤ i, 0 < u l) →
    ∃ v : ℕ → ℝ, (∀ l ≤ i, v l = u l) ∧ (∀ l ≤ i + w.length, 0 < v l) ∧
      (∀ l, i ≤ l → l < i + w.length → ∀ j ≤ l, v (l + 1) ≤ a * v l + c * v j) ∧
      D i (am u i) w = S a c v i w.length
  | [], i, u, hu => ⟨u, fun _ _ => rfl, hu, fun l h1 h2 => by simp at h2; omega, by
      ext p
      constructor
      · exact fun h => h.elim
      · rintro ⟨l, h1, h2, -⟩
        simp at h2; omega⟩
  | x :: w, i, u, hu => by
    obtain ⟨k, hk⟩ := am_nonempty u i
    have hkb := lt_bound ha hc hu hk
    have hk0 := hu k hk.1
    obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ match x with
        | T => y = a * u i + c * u k
        | N => u k < y ∧ y < a * u i + c * u k
        | E => y = u k
        | L => y < u k := by
      cases x
      · exact ⟨_, hk0.trans hkb, rfl⟩
      · obtain ⟨y, h1, h2⟩ := exists_between hkb
        exact ⟨y, hk0.trans h1, h1, h2⟩
      · exact ⟨_, hk0, rfl⟩
      · exact ⟨u k / 2, by linarith, by simp only; linarith⟩
    set u1 : ℕ → ℝ := Function.update u (i + 1) y with hu1
    have e1 : ∀ l ≤ i, u1 l = u l := fun l hl => by
      rw [hu1, Function.update_of_ne (by omega)]
    have e2 : u1 (i + 1) = y := by rw [hu1, Function.update_self]
    have ham : am u1 i = am u i := am_congr e1
    have hSt : St a c u1 i x := by
      cases x <;> refine ⟨k, ham ▸ hk, ?_⟩ <;> rw [e2, e1 k hk.1] <;> first
        | exact hy
        | (rw [e1 i le_rfl]; exact hy)
    have hu1p : ∀ l ≤ i + 1, 0 < u1 l := by
      intro l hl
      rcases Nat.le_succ_iff.1 hl with hl | rfl
      · rw [e1 l hl]; exact hu l hl
      · rw [e2]; exact hy0
    have hu1i : ∀ l ≤ i, 0 < u1 l := fun l hl => hu1p l (by omega)
    obtain ⟨v, h1, h2, h3, h4⟩ := exists_path w (i + 1) u1 hu1p
    have hv : ∀ l ≤ i, v l = u l := fun l hl => (h1 l (by omega)).trans (e1 l hl)
    have stepeq : ∀ j ≤ i, (v (i + 1) = a * v i + c * v j ↔
        u1 (i + 1) = a * u1 i + c * u1 j) := fun j hj => by
      rw [h1 _ le_rfl, h1 i (by omega), h1 j (by omega)]
    refine ⟨v, hv, fun l hl => h2 l (by simp at hl; omega), ?_, ?_⟩
    · intro l hl hl' j hj
      rcases hl.eq_or_lt with rfl | hl
      · rw [h1 _ le_rfl, h1 i (by omega), h1 j (by omega)]
        exact St_feas ha hc hu1i hSt j hj
      · exact h3 l hl (by simp at hl'; omega) j hj
    · rw [List.length_cons, S_succ, ← h4, am_succ ha hc hu1i hSt, D, ham]
      congr 1
      rw [← ham, ← St_tight ha hc hu1i hSt]
      ext p
      constructor
      · rintro ⟨j, hj, h5, h6⟩
        exact ⟨j, hj, h5, (stepeq j hj).2 h6⟩
      · rintro ⟨j, hj, h5, h6⟩
        exact ⟨j, hj, h5, (stepeq j hj).1 h6⟩

omit ha in
/-- On a path with nonnegative end the zeros form a final segment. -/
theorem zeros {u : ℕ → ℝ} (ha0 : 0 < a) (h0 : 0 < u 0) : ∀ n : ℕ, 0 ≤ u n →
    (∀ i < n, ∀ j ≤ i, u (i + 1) ≤ a * u i + c * u j) →
    ∃ k ≤ n, (∀ i ≤ k, 0 < u i) ∧ ∀ i, k < i → i ≤ n → u i = 0
  | 0, _, _ => ⟨0, le_rfl, fun i hi => by rwa [Nat.le_zero.1 hi], fun i h1 h2 => by omega⟩
  | n + 1, hn, hf => by
    have h1 := hf n (Nat.lt_succ_self n) n le_rfl
    have h2 : 0 ≤ u n := by
      by_contra h
      have : (a + c) * u n < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 h)
      linarith
    obtain ⟨k, hk, hp, hz⟩ := zeros ha0 h0 n h2 (fun i hi => hf i (by omega))
    rcases hk.eq_or_lt with rfl | hk
    · rcases hn.eq_or_lt with h3 | h3
      · exact ⟨k, by omega, hp, fun i h4 h5 => by rw [show i = k + 1 by omega, ← h3]⟩
      · refine ⟨k + 1, le_rfl, fun i hi => ?_, fun i h4 h5 => by omega⟩
        rcases Nat.le_succ_iff.1 hi with hi | rfl
        · exact hp i hi
        · exact h3
    · refine ⟨k, by omega, hp, fun i h4 h5 => ?_⟩
      rcases Nat.le_succ_iff.1 h5 with h5 | rfl
      · exact hz i h4 h5
      · rw [hz n hk le_rfl] at h1
        linarith

end Paths

end TutteFaces
