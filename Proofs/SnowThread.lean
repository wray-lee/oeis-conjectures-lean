import Proofs.SnowSeries
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Common

/-!
# Snow leopard permutations and their threads

Permutations are lists of the numbers "1, ..., n". The antipermutation of length "-1" is "none".
-/

namespace Snow

/-- The complement of a permutation. -/
def comp (l : List ℕ) : List ℕ := l.map (fun x => l.length + 1 - x)

/-- The skew sum of two permutations. -/
def skew (a b : List ℕ) : List ℕ := a.map (· + b.length) ++ b

/-- The direct sum "1 + c(p) + 1"; for the antipermutation it is "1". -/
def block : Option (List ℕ) → List ℕ
  | none => [1]
  | some l => 1 :: ((comp l).map (· + 1) ++ [l.length + 2])

/-- The skew sum of "a", "1", and "q"; for the antipermutation "q" it is "a". -/
def glue (a : List ℕ) : Option (List ℕ) → List ℕ
  | none => a
  | some l => skew a (skew [1] l)

/-- The snow leopard permutations of odd length (including the antipermutation), by the
recursive characterization of Caffrey, Egge, Michel, Rubin, and Ver Steegh. -/
inductive IsSnow : Option (List ℕ) → Prop
  | anti : IsSnow none
  | mk {p q : Option (List ℕ)} : IsSnow p → IsSnow q → IsSnow (some (glue (block p) q))

/-- The permutation induced on the even entries. -/
def evens (l : List ℕ) : List ℕ := (l.filter (fun x => x % 2 = 0)).map (· / 2)

/-- The permutation induced on the odd entries. -/
def odds (l : List ℕ) : List ℕ := (l.filter (fun x => x % 2 = 1)).map (fun x => (x + 1) / 2)

/-- The even thread of a permutation. -/
def evenThread : Option (List ℕ) → Option (List ℕ)
  | none => none
  | some l => some (evens l)

/-- The odd thread of a permutation. -/
def oddThread : Option (List ℕ) → List ℕ
  | none => []
  | some l => odds l

/-- The even thread "a" and the odd thread "b" are entangled. -/
def Entangled (a : Option (List ℕ)) (b : List ℕ) : Prop :=
  ∃ p, IsSnow p ∧ evenThread p = a ∧ oddThread p = b

/-! ### Lists -/

def Good (l : List ℕ) : Prop := ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length

@[simp] theorem length_comp (l : List ℕ) : (comp l).length = l.length := by simp [comp]
@[simp] theorem length_skew (a b : List ℕ) : (skew a b).length = a.length + b.length := by
  simp [skew]

theorem good_nil : Good [] := by simp [Good]
theorem good_one : Good [1] := by simp [Good]

theorem good_comp {l : List ℕ} (h : Good l) : Good (comp l) := by
  intro x hx
  simp only [comp, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have := h y hy
  rw [length_comp]; omega

theorem good_skew {a b : List ℕ} (ha : Good a) (hb : Good b) : Good (skew a b) := by
  intro x hx
  rw [length_skew]
  simp only [skew, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | hx
  · have := ha y hy; omega
  · have := hb x hx; omega

theorem comp_comp {l : List ℕ} (h : Good l) : comp (comp l) = l := by
  have h1 : comp (comp l) = l.map (fun x => l.length + 1 - (l.length + 1 - x)) := by
    simp [comp, List.map_map, Function.comp_def]
  rw [h1]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  have := h x hx
  simp only [id]; omega

theorem skew_assoc (a b c : List ℕ) : skew (skew a b) c = skew a (skew b c) := by
  simp [skew, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm]

theorem skew_nil (a : List ℕ) : skew a [] = a := by simp [skew]
theorem nil_skew (a : List ℕ) : skew [] a = a := by simp [skew]

/-- The length plus one; the antipermutation has length "-1". -/
def elen : Option (List ℕ) → ℕ
  | none => 0
  | some l => l.length + 1

def EGood : Option (List ℕ) → Prop
  | none => True
  | some l => Good l

@[simp] theorem length_block (a : Option (List ℕ)) : (block a).length = elen a + 1 := by
  cases a <;> simp [block, elen]

theorem length_glue (a : List ℕ) (q : Option (List ℕ)) : (glue a q).length = a.length + elen q := by
  cases q <;> simp [glue, elen]; omega

theorem good_block {a : Option (List ℕ)} (h : EGood a) : Good (block a) := by
  cases a with
  | none => exact good_one
  | some l =>
    intro x hx
    rw [length_block, elen]
    simp only [block, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩ | rfl
    · omega
    · have := good_comp h y hy
      rw [length_comp] at this; omega
    · omega

theorem good_glue {a : List ℕ} {q : Option (List ℕ)} (ha : Good a) (hq : EGood q) :
    Good (glue a q) := by
  cases q with
  | none => exact ha
  | some l => exact good_skew ha (good_skew good_one hq)

theorem comp_inj {a b : List ℕ} (ha : Good a) (hb : Good b) (h : comp a = comp b) : a = b := by
  rw [← comp_comp ha, h, comp_comp hb]

theorem block_inj {a b : Option (List ℕ)} (ha : EGood a) (hb : EGood b)
    (h : block a = block b) : a = b := by
  have hl := congrArg List.length h
  rw [length_block, length_block] at hl
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · simp [elen] at hl
  · simp [elen] at hl
  · simp only [block, List.cons.injEq, true_and] at h
    have h1 := (List.append_inj' h rfl).1
    have h2 : comp a = comp b := List.map_injective_iff.2 (fun x y h => by simpa using h) h1
    rw [comp_inj ha hb h2]

theorem skew_inj_len {a b s t : List ℕ} (h : skew a s = skew b t) (hl : a.length = b.length) :
    a = b ∧ s = t := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simpa using hl)
  subst h2
  exact ⟨List.map_injective_iff.2 (fun x y h => by simpa using h) h1, rfl⟩

/-- Skew-indecomposable. -/
def Indec (b : List ℕ) : Prop :=
  ∀ u v : List ℕ, u ≠ [] → v ≠ [] → Good u → Good v → b ≠ skew u v

theorem skew_lt {a b s t : List ℕ} (ha : Good a) (hs : Good s) (hgb : Good b) (hb : Indec b)
    (hn : a ≠ []) (h : skew a s = skew b t) : ¬ a.length < b.length := by
  intro hlt
  have hlen := congrArg List.length h
  rw [length_skew, length_skew] at hlen
  unfold skew at h
  obtain ⟨s', h1, h2⟩ : ∃ s', b.map (· + t.length) = a.map (· + s.length) ++ s' ∧ s = s' ++ t := by
    rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · exact ⟨c, h1, h2⟩
    · have := congrArg List.length h1
      simp at this; omega
  have hs' : s.length = s'.length + t.length := by rw [h2]; simp
  have h3 : b = a.map (· + s'.length) ++ s'.map (· - t.length) := by
    have := congrArg (List.map (· - t.length)) h1
    rw [List.map_append, List.map_map, List.map_map] at this
    have e1 : ((fun x => x - t.length) ∘ fun x => x + t.length) = id := by
      funext x; simp
    have e2 : ((fun x => x - t.length) ∘ fun x => x + s.length) = fun x => x + s'.length := by
      funext x; simp only [Function.comp]; omega
    rw [e1, e2, List.map_id] at this
    exact this
  have hne : s' ≠ [] := by
    rintro rfl
    simp at hs'; omega
  refine hb a (s'.map (· - t.length)) hn (by simpa using hne) ha ?_ (by simpa [skew] using h3)
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y ∈ b.map (· + t.length) := by rw [h1]; simp [hy]
  have hy2 := hs y (by rw [h2]; simp [hy])
  simp only [List.mem_map] at hy1
  obtain ⟨z, hz, rfl⟩ := hy1
  have := hgb z hz
  simp only [List.length_map]; omega

theorem indec_one : Indec [1] := by
  intro u v hu hv _ _ h
  have := congrArg List.length h
  rw [length_skew] at this
  have := List.length_pos_iff.2 hu
  have := List.length_pos_iff.2 hv
  simp at *; omega

theorem block_head (a : Option (List ℕ)) : ∃ r, block a = 1 :: r := by
  cases a with
  | none => exact ⟨[], rfl⟩
  | some l => exact ⟨_, rfl⟩

theorem indec_block (a : Option (List ℕ)) : Indec (block a) := by
  intro u v hu hv gu _ h
  obtain ⟨r, hr⟩ := block_head a
  rcases u with _ | ⟨x, u⟩
  · exact hu rfl
  · rw [hr] at h
    simp only [skew, List.map_cons, List.cons_append, List.cons.injEq] at h
    have := (gu x (by simp)).1
    have := List.length_pos_iff.2 hv
    omega

theorem indec_X {a : Option (List ℕ)} {b : List ℕ} (hb : b ≠ []) (gb : Good b) :
    Indec (comp (skew (block a) b)) := by
  intro u v hu hv gu gv h
  obtain ⟨r, hr⟩ := block_head a
  have hk := length_block a
  have hlen : (skew (block a) b).length = (block a).length + b.length := length_skew _ _
  rcases u with _ | ⟨x, u⟩
  · exact hu rfl
  have h1 := congrArg List.head? h
  have h2 := congrArg List.getLast? h
  have hx := (gu x (by simp)).1
  obtain ⟨b', y, rfl⟩ : ∃ b' y, b = b' ++ [y] := ⟨_, _, (List.dropLast_append_getLast hb).symm⟩
  obtain ⟨v', z, rfl⟩ : ∃ v' z, v = v' ++ [z] := ⟨_, _, (List.dropLast_append_getLast hv).symm⟩
  have hy := (gb y (by simp)).2
  have hz := (gv z (by simp)).2
  have s1 : (skew (block a) (b' ++ [y])).head? = some (1 + (b' ++ [y]).length) := by
    simp [skew, hr]
  have s2 : (skew (block a) (b' ++ [y])).getLast? = some y := by
    rw [skew, ← List.append_assoc, List.getLast?_concat]
  have e1 : (comp (skew (block a) (b' ++ [y]))).head?
      = some ((skew (block a) (b' ++ [y])).length + 1 - (1 + (b' ++ [y]).length)) := by
    rw [comp, List.head?_map, s1]; rfl
  have e2 : (comp (skew (block a) (b' ++ [y]))).getLast?
      = some ((skew (block a) (b' ++ [y])).length + 1 - y) := by
    rw [comp, List.getLast?_map, s2]; rfl
  have e3 : (skew (x :: u) (v' ++ [z])).head? = some (x + (v' ++ [z]).length) := by
    simp [skew]
  have e4 : (skew (x :: u) (v' ++ [z])).getLast? = some z := by
    rw [skew, ← List.append_assoc, List.getLast?_concat]
  rw [e1, e3, Option.some.injEq] at h1
  rw [e2, e4, Option.some.injEq] at h2
  omega

/-! ### Words -/

def val : Letter → List ℕ
  | .one => [1]
  | .X x => comp x

def flat : Wd → List ℕ
  | [] => []
  | x :: w => skew (val x) (flat w)

def VL : Letter → Prop
  | .one => True
  | .X x => Good x ∧ 2 ≤ x.length ∧ Indec (comp x)

theorem flat_append (u v : Wd) : flat (u ++ v) = skew (flat u) (flat v) := by
  induction u with
  | nil => simp [flat, nil_skew]
  | cons x u ih => simp only [List.cons_append, flat]; rw [ih, skew_assoc]

theorem VL.good : ∀ {l : Letter}, VL l → Good (val l)
  | .one, _ => good_one
  | .X _, h => good_comp h.1

theorem VL.indec : ∀ {l : Letter}, VL l → Indec (val l)
  | .one, _ => indec_one
  | .X _, h => h.2.2

theorem VL.pos : ∀ {l : Letter}, VL l → 1 ≤ (val l).length
  | .one, _ => le_rfl
  | .X _, h => by have := h.2.1; simp only [val, length_comp]; omega

theorem good_flat {w : Wd} (h : ∀ l ∈ w, VL l) : Good (flat w) := by
  induction w with
  | nil => exact good_nil
  | cons x w ih =>
    exact good_skew (h x (by simp)).good (ih fun l hl => h l (by simp [hl]))

theorem val_inj {x y : Letter} (hx : VL x) (hy : VL y) (h : val x = val y) : x = y := by
  have hl := congrArg List.length h
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · have := hy.2.1; simp [val] at hl; omega
  · have := hx.2.1; simp [val] at hl; omega
  · rw [comp_inj hx.1 hy.1 h]

theorem flat_inj {w w' : Wd} (h : ∀ l ∈ w, VL l) (h' : ∀ l ∈ w', VL l)
    (e : flat w = flat w') : w = w' := by
  induction w generalizing w' with
  | nil =>
    rcases w' with _ | ⟨y, w'⟩
    · rfl
    · have h1 := congrArg List.length e
      have h2 := (h' y (by simp)).pos
      simp only [flat, length_skew, List.length_nil] at h1; omega
  | cons x w ih =>
    have vx := h x (by simp)
    have gw := good_flat fun l hl => h l (List.mem_cons_of_mem _ hl)
    rcases w' with _ | ⟨y, w'⟩
    · have h1 := congrArg List.length e
      have h2 := vx.pos
      simp only [flat, length_skew, List.length_nil] at h1; omega
    · have vy := h' y (by simp)
      have gw' := good_flat fun l hl => h' l (List.mem_cons_of_mem _ hl)
      simp only [flat] at e
      have nx : val x ≠ [] := List.length_pos_iff.1 vx.pos
      have ny : val y ≠ [] := List.length_pos_iff.1 vy.pos
      have l1 := skew_lt vx.good gw vy.good vy.indec nx e
      have l2 := skew_lt vy.good gw' vx.good vx.indec ny e.symm
      obtain ⟨e1, e2⟩ := skew_inj_len e (by omega)
      rw [val_inj vx vy e1, ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
        (fun l hl => h' l (List.mem_cons_of_mem _ hl)) e2]

/-! ### Trees -/

inductive T
  | leaf
  | node (p q : T)

namespace T

def size : T → ℕ
  | leaf => 0
  | node p q => size p + size q + 1

/-- The snow leopard permutation of a tree. -/
def pi : T → Option (List ℕ)
  | leaf => none
  | node p q => some (glue (block (pi p)) (pi q))

mutual
/-- The even thread of a tree. -/
def e : T → Option (List ℕ)
  | leaf => none
  | node p q => some (glue (comp (o p)) (e q))
/-- The odd thread of a tree. -/
def o : T → List ℕ
  | leaf => []
  | node p q => skew (block (e p)) (o q)
end

theorem eo_size : ∀ t : T, elen (e t) = size t ∧ (o t).length = size t ∧ EGood (e t) ∧ Good (o t)
  | leaf => ⟨rfl, rfl, trivial, good_nil⟩
  | node p q => by
    obtain ⟨p1, p2, p3, p4⟩ := eo_size p
    obtain ⟨q1, q2, q3, q4⟩ := eo_size q
    refine ⟨?_, ?_, good_glue (good_comp p4) q3, good_skew (good_block p3) q4⟩
    · rw [e, elen, length_glue, length_comp, size]; omega
    · rw [o, length_skew, length_block, size]; omega

theorem size_eq_zero {t : T} : size t = 0 ↔ t = leaf := by
  cases t <;> simp [size]

theorem o_inj {p q p' q' : T} (h : o (node p q) = o (node p' q')) : e p = e p' ∧ o q = o q' := by
  obtain ⟨_, _, p3, _⟩ := eo_size p
  obtain ⟨_, _, _, q4⟩ := eo_size q
  obtain ⟨_, _, p3', _⟩ := eo_size p'
  obtain ⟨_, _, _, q4'⟩ := eo_size q'
  rw [o, o] at h
  have n1 : ∀ a, block a ≠ [] := fun a => by
    obtain ⟨r, hr⟩ := block_head a
    rw [hr]; simp
  have l1 := skew_lt (good_block p3) q4 (good_block p3') (indec_block _) (n1 _) h
  have l2 := skew_lt (good_block p3') q4' (good_block p3) (indec_block _) (n1 _) h.symm
  obtain ⟨h1, h2⟩ := skew_inj_len h (by omega)
  exact ⟨block_inj p3 p3' h1, h2⟩

theorem glue_inj {a b : List ℕ} {s t : Option (List ℕ)} (hl : a.length = b.length)
    (h : glue a s = glue b t) : a = b ∧ s = t := by
  have h1 := congrArg List.length h
  rw [length_glue, length_glue] at h1
  rcases s with _ | s <;> rcases t with _ | t
  · exact ⟨h, rfl⟩
  · simp [elen] at h1; omega
  · simp [elen] at h1; omega
  · obtain ⟨h2, h3⟩ := skew_inj_len h hl
    exact ⟨h2, by rw [(skew_inj_len h3 rfl).2]⟩

/-- A tree is determined by its two threads. -/
theorem eo_inj : ∀ t t' : T, e t = e t' → o t = o t' → t = t'
  | leaf, t', _, h2 => by
    have := congrArg List.length h2
    rw [(eo_size _).2.1, (eo_size _).2.1] at this
    exact (size_eq_zero.1 this.symm).symm
  | node p q, leaf, _, h2 => by
    have := congrArg List.length h2
    rw [(eo_size _).2.1, (eo_size _).2.1] at this
    simp [size] at this
  | node p q, node p' q', h1, h2 => by
    obtain ⟨h3, h4⟩ := o_inj h2
    rw [e, e, Option.some.injEq] at h1
    have hl : (comp (o p)).length = (comp (o p')).length := by
      rw [length_comp, length_comp, (eo_size p).2.1, (eo_size p').2.1, ← (eo_size p).1,
        ← (eo_size p').1, h3]
    obtain ⟨h5, h6⟩ := glue_inj hl h1
    rw [eo_inj p p' h3 (comp_inj (eo_size p).2.2.2 (eo_size p').2.2.2 h5), eo_inj q q' h6 h4]

/-- The word of the complement of the odd thread, and the word of the even thread. -/
def ww : T → Wd × Wd
  | leaf => ([], [])
  | node p q =>
    (match q with
      | leaf => match p with
        | leaf => [.one]
        | node _ _ => .one :: ((ww p).2 ++ [.one])
      | node _ _ => [.X (skew (block (e p)) (o q))],
     (ww p).1 ++ match q with
      | leaf => []
      | node _ _ => .one :: (ww q).2)

/-- The word of the complement of the odd thread. -/
def uw (t : T) : Wd := (ww t).1
/-- The word of the even thread of a tree with at least one node. -/
def word (t : T) : Wd := (ww t).2

theorem uw1 : uw leaf = [] := rfl
theorem uw2 : uw (node leaf leaf) = [.one] := rfl
theorem uw3 (a b : T) : uw (node (node a b) leaf) = .one :: (word (node a b) ++ [.one]) := rfl
theorem uw4 (p c d : T) :
    uw (node p (node c d)) = [.X (skew (block (e p)) (o (node c d)))] := rfl
theorem word1 : word leaf = [] := rfl
theorem word2 (p : T) : word (node p leaf) = uw p := List.append_nil _
theorem word3 (p c d : T) :
    word (node p (node c d)) = uw p ++ (.one :: word (node c d)) := rfl

theorem comp_block (l : List ℕ) (h : Good l) :
    comp (block (some l)) = skew [1] (skew l [1]) := by
  have e1 : (block (some l)).length = l.length + 2 := by simp [elen]
  rw [comp, e1]
  simp only [block, comp, skew, List.map_cons, List.map_append, List.map_map, List.map_nil,
    List.length_append, List.length_map, List.length_singleton, List.cons_append, List.nil_append]
  refine List.cons_eq_cons.2 ⟨by omega, ?_⟩
  congr 1
  · apply List.map_congr_left
    intro x hx
    have := h x hx
    simp only [Function.comp]; omega
  · simp

theorem flat_ww (t : T) :
    flat (uw t) = comp (o t) ∧ (t ≠ leaf → e t = some (flat (word t))) := by
  induction t with
  | leaf => exact ⟨by simp [uw1, flat, o, comp], fun h => absurd rfl h⟩
  | node p q ihp ihq =>
    constructor
    · rcases q with _ | ⟨c, d⟩
      · rcases p with _ | ⟨a, b⟩
        · simp [uw2, flat, o, comp, e, block, skew, val]
        · have h := ihp.2 (by simp)
          have hg := (eo_size (node a b)).2.2.1
          rw [h] at hg
          have h1 : o (node (node a b) leaf) = block (some (flat (word (node a b)))) := by
            rw [o, h, o, skew_nil]
          rw [h1, comp_block _ hg, uw3, flat, flat_append]
          simp only [val, flat, skew_nil]
      · rw [uw4, flat, flat, skew_nil, val]
        conv_rhs => rw [o]
    · intro _
      rcases q with _ | ⟨c, d⟩
      · rw [e, ← ihp.1, word2]; rfl
      · rw [e, ihq.2 (by simp), ← ihp.1, word3, flat_append, flat]; rfl

theorem vl_ww (t : T) : (∀ l ∈ uw t, VL l) ∧ ∀ l ∈ word t, VL l := by
  induction t with
  | leaf => simp [uw1, word1]
  | node p q ihp ihq =>
    constructor
    · rcases q with _ | ⟨c, d⟩
      · rcases p with _ | ⟨a, b⟩
        · simp [uw2, VL]
        · intro l hl
          simp only [uw3, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | hl | rfl
          · trivial
          · exact ihp.2 l hl
          · trivial
      · intro l hl
        rw [uw4, List.mem_singleton] at hl
        subst hl
        have hb := eo_size (node p (node c d))
        have hq := eo_size (node c d)
        refine ⟨by have := hb.2.2.2; rwa [o] at this, ?_, indec_X ?_ hq.2.2.2⟩
        · rw [length_skew, hq.2.1, length_block, size]; omega
        · rw [← List.length_pos_iff, hq.2.1, size]; omega
    · rcases q with _ | ⟨c, d⟩
      · rw [word2]; exact ihp.1
      · intro l hl
        simp only [word3, List.mem_cons, List.mem_append] at hl
        rcases hl with hl | rfl | hl
        · exact ihp.1 l hl
        · trivial
        · exact ihq.2 l hl

/-- The word "[X x]" belongs to the trees with odd thread "x" and at least two blocks. -/
theorem uw_X {p : T} {x : List ℕ} : uw p = [.X x] ↔ x = o p ∧ ∃ a c d, p = node a (node c d) := by
  match p with
  | leaf => simp [uw1]
  | node leaf leaf => simp [uw2]
  | node (node a b) leaf => simp [uw3]
  | node p (node c d) =>
    simp only [uw4, List.cons.injEq, Letter.X.injEq, and_true, node.injEq]
    rw [o]
    constructor
    · intro h; exact ⟨h.symm, p, c, d, rfl, rfl, rfl⟩
    · intro h; exact h.1.symm

/-- The letters "X x" come from smaller trees. -/
theorem sub_ww (t : T) : (∀ x, .X x ∈ uw t → ∃ s, size s ≤ size t ∧ uw s = [.X x]) ∧
    ∀ x, .X x ∈ word t → ∃ s, size s < size t ∧ uw s = [.X x] := by
  induction t with
  | leaf => simp [uw1, word1]
  | node p q ihp ihq =>
    constructor
    · rcases q with _ | ⟨c, d⟩
      · rcases p with _ | ⟨a, b⟩
        · simp [uw2]
        · intro x hx
          simp only [uw3, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, reduceCtorEq,
            false_or] at hx
          obtain ⟨s, h1, h2⟩ := ihp.2 x hx
          exact ⟨s, by rw [size.eq_2 (node a b)]; omega, h2⟩
      · intro x hx
        simp only [uw4, List.mem_singleton, Letter.X.injEq] at hx
        exact ⟨_, le_rfl, by rw [uw4, hx]⟩
    · rcases q with _ | ⟨c, d⟩
      · intro x hx
        rw [word2] at hx
        obtain ⟨s, h1, h2⟩ := ihp.1 x hx
        exact ⟨s, by rw [size]; omega, h2⟩
      · intro x hx
        simp only [word3, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at hx
        rcases hx with hx | hx
        · obtain ⟨s, h1, h2⟩ := ihp.1 x hx
          exact ⟨s, by rw [size]; omega, h2⟩
        · obtain ⟨s, h1, h2⟩ := ihq.2 x hx
          exact ⟨s, by rw [size.eq_2 p]; omega, h2⟩

/-! ### The threads of the permutation of a tree -/

theorem evens_skew {a b : List ℕ} (hb : b.length % 2 = 0) :
    evens (skew a b) = (evens a).map (· + b.length / 2) ++ evens b := by
  simp only [evens, skew, List.filter_append, List.map_append, List.filter_map, List.map_map]
  congr 1
  have h1 : ((fun x => decide (x % 2 = 0)) ∘ fun x => x + b.length)
      = fun x => decide (x % 2 = 0) := by
    funext x; simp only [Function.comp, decide_eq_decide]; omega
  rw [h1]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp]; omega

theorem odds_skew {a b : List ℕ} (hb : b.length % 2 = 0) :
    odds (skew a b) = (odds a).map (· + b.length / 2) ++ odds b := by
  simp only [odds, skew, List.filter_append, List.map_append, List.filter_map, List.map_map]
  congr 1
  have h1 : ((fun x => decide (x % 2 = 1)) ∘ fun x => x + b.length)
      = fun x => decide (x % 2 = 1) := by
    funext x; simp only [Function.comp, decide_eq_decide]; omega
  rw [h1]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp]; omega

theorem evens_one_skew {l : List ℕ} (hl : l.length % 2 = 1) :
    evens (skew [1] l) = ((l.length + 1) / 2) :: evens l := by
  have h : (1 + l.length) % 2 = 0 := by omega
  have h2 : (l.length + 1) % 2 = 0 := by omega
  simp [evens, skew, h, h2, Nat.add_comm]

theorem odds_one_skew {l : List ℕ} (hl : l.length % 2 = 1) :
    odds (skew [1] l) = odds l := by
  have h : (1 + l.length) % 2 = 0 := by omega
  simp [odds, skew, h]

theorem map_filter_eq {l : List ℕ} {f g h : ℕ → ℕ} {p q : ℕ → Bool}
    (h1 : ∀ x ∈ l, p (f x) = q x) (h2 : ∀ x ∈ l, q x = true → g (f x) = h x) :
    ((l.map f).filter p).map g = (l.filter q).map h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih := ih (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx]))
    have ha := h1 a (by simp)
    have hb := h2 a (by simp)
    simp only [List.map_cons, List.filter_cons, ha]
    split
    · next hq => simp only [List.map_cons, ih, hb hq]
    · exact ih

theorem evens_block {l : List ℕ} {m : ℕ} (hm : l.length + 1 = 2 * m) (hl : Good l)
    (ho : (odds l).length = m) : evens (block (some l)) = comp (odds l) := by
  have h2 : (l.length + 2) % 2 = 1 := by omega
  have h3 : evens (block (some l))
      = (((l.map fun x => l.length + 1 - x + 1)).filter (fun x => x % 2 = 0)).map (· / 2) := by
    simp [evens, block, comp, List.filter_cons, h2, List.map_map, Function.comp_def]
  rw [h3, comp, ho, odds, List.map_map]
  apply map_filter_eq
  · intro x hx
    have := hl x hx
    simp only [decide_eq_decide]; omega
  · intro x hx hq
    have := hl x hx
    simp only [decide_eq_true_eq] at hq
    simp only [Function.comp]; omega

theorem odds_block {l : List ℕ} {m : ℕ} (hm : l.length + 1 = 2 * m) (hl : Good l)
    (he : (evens l).length + 1 = m) : odds (block (some l)) = block (some (evens l)) := by
  have h2 : (l.length + 2) % 2 = 1 := by omega
  have h3 : odds (block (some l))
      = 1 :: ((((l.map fun x => l.length + 1 - x + 1)).filter (fun x => x % 2 = 1)).map
        (fun x => (x + 1) / 2) ++ [(l.length + 2 + 1) / 2]) := by
    simp [odds, block, comp, List.filter_cons, h2, List.map_map, Function.comp_def]
  have h4 : (((l.map fun x => l.length + 1 - x + 1)).filter (fun x => x % 2 = 1)).map
        (fun x => (x + 1) / 2) = (comp (evens l)).map (· + 1) := by
    have h5 : (comp (evens l)).map (· + 1)
        = (l.filter (fun x => x % 2 = 0)).map (fun x => (evens l).length + 1 - x / 2 + 1) := by
      simp only [comp, List.map_map]
      conv_lhs => rw [evens, List.map_map]
      rfl
    rw [h5]
    apply map_filter_eq
    · intro x hx
      have := hl x hx
      simp only [decide_eq_decide]; omega
    · intro x hx hq
      have := hl x hx
      simp only [decide_eq_true_eq] at hq
      omega
  rw [h3, h4, block]
  congr 3
  omega

theorem pi_size (t : T) : elen (pi t) = 2 * size t ∧ EGood (pi t) := by
  induction t with
  | leaf => exact ⟨rfl, trivial⟩
  | node p q ihp ihq =>
    refine ⟨?_, good_glue (good_block ihp.2) ihq.2⟩
    rw [pi, elen, length_glue, length_block, ihp.1, ihq.1, size]; ring

/-- The threads of the permutation of a tree are the threads of the tree. -/
theorem pi_threads (t : T) : evenThread (pi t) = e t ∧ oddThread (pi t) = o t := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | node p q ihp ihq =>
    have hb : evens (block (pi p)) = comp (o p) ∧ odds (block (pi p)) = block (e p) := by
      have hs := pi_size p
      have hz := eo_size p
      rw [← ihp.1, ← ihp.2] at hz ⊢
      rcases hp : pi p with _ | l
      · simp [evenThread, oddThread, block, evens, odds, comp]
      · rw [hp] at hs hz
        simp only [evenThread, oddThread, elen] at hs hz ⊢
        exact ⟨evens_block hs.1 hs.2 hz.2.1, odds_block hs.1 hs.2 hz.1⟩
    have hs := pi_size q
    have hz := eo_size q
    rw [pi, e, o, evenThread, oddThread, ← ihq.1, ← ihq.2, ← hb.1, ← hb.2]
    rw [← ihq.1, ← ihq.2] at hz
    rcases hq : pi q with _ | l
    · simp [glue, evenThread, oddThread, skew_nil]
    · rw [hq] at hs hz
      simp only [evenThread, oddThread, elen] at hs hz
      have h1 : l.length % 2 = 1 := by omega
      have h2 : (skew [1] l).length = 2 * size q := by
        rw [length_skew, List.length_singleton]; omega
      have h3 : (skew [1] l).length % 2 = 0 := by omega
      have h4 : (l.length + 1) / 2 = (evens l).length + 1 := by omega
      have h5 : (skew [1] l).length / 2 = (evens l).length + 1 := by omega
      have h6 : (skew [1] l).length / 2 = (odds l).length := by omega
      simp only [glue, evenThread, oddThread]
      rw [evens_skew h3, odds_skew h3, evens_one_skew h1, odds_one_skew h1]
      refine ⟨?_, by rw [h6]; rfl⟩
      rw [h4, h5]
      simp [skew, Nat.add_comm]

theorem isSnow_iff {x : Option (List ℕ)} : IsSnow x ↔ ∃ t, pi t = x := by
  constructor
  · intro h
    induction h with
    | anti => exact ⟨leaf, rfl⟩
    | mk _ _ ihp ihq =>
      obtain ⟨p, rfl⟩ := ihp
      obtain ⟨q, rfl⟩ := ihq
      exact ⟨node p q, rfl⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | leaf => exact .anti
    | node p q ihp ihq => exact .mk ihp ihq

theorem entangled_iff {a : Option (List ℕ)} {b : List ℕ} :
    Entangled a b ↔ ∃ t, e t = a ∧ o t = b := by
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    obtain ⟨t, rfl⟩ := isSnow_iff.1 hx
    exact ⟨t, by rw [← h1, (pi_threads t).1], by rw [← h2, (pi_threads t).2]⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨pi t, isSnow_iff.2 ⟨t, rfl⟩, by rw [← h1, (pi_threads t).1], by
      rw [← h2, (pi_threads t).2]⟩

end T

end Snow
