import Proofs.GrStack
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The greedy alt `ν`-Tamari posets are join-semilattices

The greedy order on paths corresponds to the relation `Rel` on codes.
-/

open Relation Finset

namespace Greedy

open S

variable {δ : ℕ → ℕ} {d : ℕ}

lemma cod_insert {D X : List S} {i s : ℕ} {st₁ st₂ : List ℕ} (hD : Fit δ D i st₁.length)
    (h1 : s ∉ st₁) (hs : s < top δ d i) :
    cod δ d (D ++ E :: X) i (st₁ ++ s :: st₂) =
      Function.update (cod δ d (D ++ X) i (st₁ ++ st₂)) s (i + D.count N) := by
  induction D generalizing i st₁ with
  | nil =>
    obtain rfl : st₁ = [] := List.length_eq_zero_iff.1 hD
    simp [cod]
  | cons q D ih =>
    cases q with
    | N =>
      have key := ih (i := i + 1) (st₁ := push δ d i st₁) (fit_N hD)
        (fun h => (mem_push.1 h).elim (fun h => absurd hs (not_lt.2 h.1)) h1)
        (hs.trans_le (top_mono (Nat.le_succ i)))
      simp only [push, List.append_assoc] at key
      rw [count_N, show i + (D.count N + 1) = i + 1 + D.count N by ring]
      simpa only [List.cons_append, cod, push] using key
    | E =>
      cases st₁ with
      | nil => exact hD.elim
      | cons q st₁ =>
        have hne : s ≠ q := fun h => h1 (by simp [h])
        have key := ih (i := i) (st₁ := st₁) hD (fun h => h1 (by simp [h])) hs
        simp only [List.cons_append, cod, count_E]
        rw [key, Function.update_comm hne]

/-- The effect of a rotation at the first step. -/
lemma cod_rot {D B : List S} {i s : ℕ} {st : List ℕ} (hD : Fit δ D i 0) (hs : s < top δ d i) :
    cod δ d (D ++ E :: B) i (s :: st) =
      Function.update (cod δ d (E :: (D ++ B)) i (s :: st)) s (i + D.count N) := by
  have := cod_insert (d := d) (X := B) (st₁ := []) (st₂ := st) hD (by simp) hs
  simpa [cod] using this

/-- A rotation changes the code of one slot, to an allowed value. -/
lemma rot_cod {A D B : List S} {i n : ℕ} {st : List ℕ}
    (hw : Fit δ (A ++ E :: (D ++ B)) i st.length) (hst : OK δ d i st)
    (hD : Run δ (i + A.count N) D) (hB : ∀ B', B ≠ N :: B')
    (hn : i + (A ++ E :: (D ++ B)).count N = n) :
    ∃ v k, cod δ d (A ++ (D ++ E :: B)) i st =
        Function.update (cod δ d (A ++ E :: (D ++ B)) i st) v k ∧
      Dom δ d i st v ∧
      (k = n ∨ ∃ u < v, Dom δ d i st u ∧ v < top δ d k ∧
        cod δ d (A ++ E :: (D ++ B)) i st u = k) := by
  induction A generalizing i st with
  | nil =>
    cases st with
    | nil => exact hw.elim
    | cons s st =>
      have hw' : Fit δ (D ++ B) i st.length := hw
      rw [List.count_nil, add_zero] at hD
      obtain ⟨hD0, D', rfl⟩ := hD.fit
      have hsi : s < top δ d i := hst.lt s (by simp)
      refine ⟨s, i + (N :: D').count N, cod_rot hD0 hsi, Or.inl (by simp), ?_⟩
      cases B with
      | nil => left; simpa using hn
      | cons x B =>
        cases x with
        | N => exact absurd rfl (hB B)
        | E =>
          right
          rw [show st.length = 0 + st.length by simp] at hw'
          have hB' := (fit_append hD0).1 hw'
          cases st with
          | nil => exact hB'.elim
          | cons u st =>
            have hu : u < s := hst.gt (by simp)
            refine ⟨u, hu, Or.inl (by simp), hsi.trans_le (top_mono (Nat.le_add_right _ _)), ?_⟩
            have := cod_rot (d := d) (B := B) (st := st) hD0 (hu.trans hsi)
            show Function.update (cod δ d ((N :: D') ++ E :: B) i (u :: st)) s i u = _
            rw [Function.update_of_ne hu.ne, this, Function.update_self]
  | cons q A ih =>
    cases q with
    | N =>
      rw [count_N, show i + (A.count N + 1) = i + 1 + A.count N by ring] at hD
      obtain ⟨v, k, h1, h2, h3⟩ := ih (fit_N hw) hst.push hD
        (by rw [List.cons_append, count_N] at hn; omega)
      exact ⟨v, k, h1, dom_push.1 h2, h3.imp id fun ⟨u, hu, hd, h⟩ => ⟨u, hu, dom_push.1 hd, h⟩⟩
    | E =>
      cases st with
      | nil => exact hw.elim
      | cons s st =>
        rw [count_E] at hD
        obtain ⟨v, k, h1, h2, h3⟩ := ih (st := st) hw hst.pop hD
          (by rwa [List.cons_append, count_E] at hn)
        have hvs := hst.dom_ne h2
        refine ⟨v, k, ?_, dom_cons h2, h3.imp id fun ⟨u, hu, hd, hv, h⟩ =>
          ⟨u, hu, dom_cons hd, hv, ?_⟩⟩
        · simp only [List.cons_append, cod]
          rw [h1, Function.update_comm hvs]
        · simp only [List.cons_append, cod]
          rw [Function.update_of_ne (hst.dom_ne hd), h]

/-- A slot which is the lowest one closed in its row can be moved by a rotation. -/
lemma cod_pick {n : ℕ} {w : List S} {i v : ℕ} {st : List ℕ} (hw : Fit δ w i st.length)
    (hst : OK δ d i st) (hn : i + w.count N = n) (hv : Dom δ d i st v)
    (h1 : cod δ d w i st v < n)
    (h2 : ∀ u < v, Dom δ d i st u → cod δ d w i st u ≠ cod δ d w i st v) :
    ∃ A D B k, w = A ++ E :: (D ++ B) ∧ Run δ (i + A.count N) D ∧ (∀ B', B ≠ N :: B') ∧
      cod δ d (A ++ (D ++ E :: B)) i st = Function.update (cod δ d w i st) v k ∧
      cod δ d w i st v < k := by
  induction w generalizing i st with
  | nil => simp [cod] at h1 hn; omega
  | cons q w ih =>
    cases q with
    | N =>
      rw [count_N] at hn
      obtain ⟨A, D, B, k, rfl, h3, h4, h5, h6⟩ := ih (fit_N hw) hst.push (by omega)
        (dom_push.2 hv) h1 fun u hu hd => h2 u hu (dom_push.1 hd)
      refine ⟨N :: A, D, B, k, rfl, ?_, h4, h5, h6⟩
      rwa [count_N, show i + (A.count N + 1) = i + 1 + A.count N by ring]
    | E =>
      cases st with
      | nil => exact hw.elim
      | cons s st =>
        rw [count_E] at hn
        have hw' : Fit δ w i st.length := hw
        by_cases hvs : v = s
        · subst hvs
          simp only [cod, Function.update_self] at h1 h2
          cases w with
          | nil => simp at hn; omega
          | cons q w =>
            cases q with
            | E =>
              cases st with
              | nil => exact hw'.elim
              | cons u st =>
                have hu : u < v := hst.gt (by simp)
                refine absurd ?_ (h2 u hu (Or.inl (by simp)))
                rw [Function.update_of_ne hu.ne, cod, Function.update_self]
            | N =>
              rw [show st.length = 0 + st.length by simp] at hw'
              obtain ⟨D, B, h3, h4, h5⟩ := run_cut hw'
              cases D with
              | nil => exact absurd h3.symm (h5 w)
              | cons q D =>
                obtain ⟨rfl, rfl⟩ : N = q ∧ w = D ++ B := by simpa using h3
                refine ⟨[], N :: D, B, i + (N :: D).count N, rfl, run_of_fit h4, h5,
                  cod_rot h4 (hst.lt v (by simp)), ?_⟩
                simp only [cod, Function.update_self, count_N]
                omega
        · have hv' := dom_of_ne hv hvs
          simp only [cod, Function.update_of_ne hvs] at h1 h2 ⊢
          obtain ⟨A, D, B, k, rfl, h3, h4, h5, h6⟩ := ih hw' hst.pop hn hv' h1
            fun u hu hd => by
              have := h2 u hu (dom_cons hd)
              rwa [Function.update_of_ne (hst.dom_ne hd)] at this
          refine ⟨E :: A, D, B, k, rfl, by rwa [count_E], h4, ?_, h6⟩
          simp only [List.cons_append, cod]
          rw [h5, Function.update_comm hvs]

lemma Rot.fit {w w' : List S} {h : ℕ} (hr : Rot δ w w') (hw : Fit δ w 0 h) : Fit δ w' 0 h := by
  obtain ⟨A, D, B, rfl, rfl, hD, -⟩ := hr
  rw [show A.count N = 0 + A.count N by simp] at hD
  generalize (0 : ℕ) = i at hD hw ⊢
  induction A generalizing i h with
  | nil =>
    rw [List.count_nil, add_zero] at hD
    cases h with
    | zero => exact hw.elim
    | succ h =>
      have hw' : Fit δ (D ++ B) i (0 + h) := by rw [zero_add]; exact hw
      have hB : Fit δ B (i + D.count N) h := (fit_append hD.fit.1).1 hw'
      have hB' : Fit δ (E :: B) (i + D.count N) (h + 1) := hB
      have := (fit_append hD.fit.1).2 hB'
      rwa [zero_add] at this
  | cons q A ih =>
    cases q with
    | N =>
      rw [count_N, show i + (A.count N + 1) = i + 1 + A.count N by ring] at hD
      exact ih (i := i + 1) (h := h + δ (i + 1)) hD hw
    | E =>
      cases h with
      | zero => exact hw.elim
      | succ h => exact ih (i := i) (h := h) (by rwa [count_E] at hD) hw

lemma Rot.count {w w' : List S} (hr : Rot δ w w') (s : S) : w'.count s = w.count s := by
  obtain ⟨A, D, B, rfl, rfl, -, -⟩ := hr
  cases s <;> simp; omega

/-! ### The whole path -/

/-- The initial stack. -/
def st₀ (d : ℕ) : List ℕ := (List.range d).reverse

lemma ok₀ : OK δ d 0 (st₀ d) :=
  ⟨by rw [st₀, List.pairwise_reverse]; exact List.pairwise_lt_range, fun x hx => by
    simpa [st₀, top] using hx⟩

lemma dom₀ (x : ℕ) : Dom δ d 0 (st₀ d) x := by
  rcases lt_or_ge x d with h | h
  · exact Or.inl (by simpa [st₀] using h)
  · exact Or.inr h

@[simp] lemma length₀ : (st₀ d).length = d := by simp [st₀]

variable (δ d) in
/-- The code of a path. -/
def code (w : List S) : ℕ → ℕ := cod δ d w 0 (st₀ d)

variable {n : ℕ} {w w' : List S}

lemma code_valid (hw : Fit δ w 0 d) (hn : w.count N = n) : Valid (top δ d) n (code δ d w) := by
  have key := cod_spec (d := d) (n := n) (w := w) (i := 0) (st := st₀ d) (by simpa using hw) ok₀
    (by simpa using hn)
  exact ⟨fun x => (key x (dom₀ x)).2.1, fun x => (key x (dom₀ x)).2.2.1,
    fun v x hv hx => (key x (dom₀ x)).2.2.2 v (dom₀ v) hv hx⟩

lemma code_inj (hw : Fit δ w 0 d) (hw' : Fit δ w' 0 d) (hn : w.count N = w'.count N)
    (h : code δ d w = code δ d w') : w = w' :=
  cod_inj (st := st₀ d) (by simpa using hw) (by simpa using hw') ok₀ hn fun x _ => congrFun h x

lemma code_surj {a : ℕ → ℕ} (ha : Valid (top δ d) n a) :
    ∃ w, Fit δ w 0 d ∧ w.count N = n ∧ code δ d w = a := by
  obtain ⟨w, h1, h2, h3⟩ := cod_surj ha (Nat.zero_le n) ok₀ (fun _ _ => Nat.zero_le _)
  exact ⟨w, by simpa using h1, by simpa using h2, funext fun x => h3 x (dom₀ x)⟩

lemma Rot.rel (hr : Rot δ w w') (hw : Fit δ w 0 d) (hn : w.count N = n) :
    Rel (top δ d) n (code δ d w) (code δ d w') := by
  have hv := code_valid hw hn
  obtain ⟨A, D, B, rfl, rfl, hD, hB⟩ := hr
  obtain ⟨v, k, h1, -, h3⟩ := rot_cod (d := d) (i := 0) (n := n) (st := st₀ d) (by simpa using hw)
    ok₀ (by simpa using hD) hB (by simpa using hn)
  intro x
  have h1' : code δ d (A ++ (D ++ E :: B)) =
      Function.update (code δ d (A ++ E :: (D ++ B))) v k := h1
  rw [h1']
  by_cases hx : x = v
  · subst hx
    rw [Function.update_self]
    exact h3.imp id fun ⟨u, hu, _, h, e⟩ => ⟨u, hu.le, h, e⟩
  · rw [Function.update_of_ne hx]
    exact hv.self x

lemma rel_of_reach (h : ReflTransGen (Rot δ) w w') (hw : Fit δ w 0 d) (hn : w.count N = n) :
    Rel (top δ d) n (code δ d w) (code δ d w') ∧ Fit δ w' 0 d ∧ w'.count N = n := by
  induction h with
  | refl => exact ⟨.refl (code_valid hw hn), hw, hn⟩
  | tail _ hr ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨h1.trans (hr.rel h2 h3), hr.fit h2, (hr.count N).trans h3⟩

lemma reach_of_rel (hw : Fit δ w 0 d) (hn : w.count N = n) (hw' : Fit δ w' 0 d)
    (hn' : w'.count N = n) (h : Rel (top δ d) n (code δ d w) (code δ d w')) :
    ReflTransGen (Rot δ) w w' := by
  induction hm : ∑ x ∈ range (top δ d n), (n - code δ d w x) using Nat.strong_induction_on
    generalizing w with
  | _ m ih =>
  by_cases he : code δ d w = code δ d w'
  · rw [code_inj hw hw' (hn.trans hn'.symm) he]
  have ha := code_valid hw hn
  obtain ⟨v, h1, h2, h3⟩ := exists_pick ha (code_valid hw' hn') h he
  obtain ⟨A, D, B, k, hwe, h4, h5, h6, h7⟩ := cod_pick (st := st₀ d) (by simpa using hw) ok₀
    (by simpa using hn) (dom₀ v) h1 fun u hu _ => h2 u hu
  have hr : Rot δ w (A ++ (D ++ E :: B)) := ⟨A, D, B, hwe, rfl, by simpa using h4, h5⟩
  have h6' : code δ d (A ++ (D ++ E :: B)) = Function.update (code δ d w) v k := h6
  refine .head hr (ih _ ?_ (hr.fit hw) ((hr.count N).trans hn) ?_ rfl)
  · rw [← hm, h6']
    have hvT : v < top δ d n :=
      ((ha.live v).resolve_right h1.ne).trans_le (top_mono h1.le)
    refine sum_lt_sum (fun x _ => ?_) ⟨v, mem_range.2 hvT, ?_⟩
    · by_cases hx : x = v
      · subst hx
        rw [Function.update_self]
        have : code δ d w x < k := h7
        omega
      · rw [Function.update_of_ne hx]
    · rw [Function.update_self]
      have : code δ d w v < k := h7
      omega
  · rw [h6']
    exact h3 k h7

/-! ### `ν`-paths -/

/-- The paths weakly above `ν = E^(ν 0) N E^(ν 1) ⋯ N E^(ν n)` with the same endpoints. -/
@[ext] structure NuPath (ν : ℕ → ℕ) (n : ℕ) where
  /-- The steps of the path. -/
  steps : List S
  north : steps.count N = n
  east : steps.count E = ∑ j ∈ range (n + 1), ν j
  above : ∀ p, p <+: steps → p.count E ≤ ∑ j ∈ range (p.count N + 1), ν j

variable {ν : ℕ → ℕ}

variable (δ) in
/-- The greedy alt `ν`-Tamari order: the reflexive transitive closure of greedy `δ`-rotations. -/
def GTam (a b : NuPath ν n) : Prop :=
  ReflTransGen (fun a b : NuPath ν n => Rot δ a.steps b.steps) a b

lemma fit_of_prefix {i h : ℕ}
    (h1 : ∀ p, p <+: w → p.count E ≤ h + ∑ j ∈ range (p.count N), δ (i + j + 1))
    (h2 : w.count E = h + ∑ j ∈ range (w.count N), δ (i + j + 1)) : Fit δ w i h := by
  induction w generalizing i h with
  | nil => simp at h2; simp [h2]
  | cons s w ih =>
    have hs : ∀ m, h + ∑ j ∈ range (m + 1), δ (i + j + 1) =
        h + δ (i + 1) + ∑ j ∈ range m, δ (i + 1 + j + 1) := fun m => by
      rw [sum_range_succ', add_zero, add_assoc, add_comm (∑ j ∈ range m, _)]
      simp only [show ∀ j, i + (j + 1) + 1 = i + 1 + j + 1 from fun j => by ring]
    cases s with
    | N =>
      refine ih (i := i + 1) (h := h + δ (i + 1)) (fun p hp => ?_) ?_
      · have := h1 (N :: p) (List.cons_prefix_cons.2 ⟨rfl, hp⟩)
        rw [count_N, hs] at this
        simpa using this
      · rw [count_N, hs] at h2
        simpa using h2
    | E =>
      cases h with
      | zero => simpa using h1 [E] (by simp)
      | succ h =>
        refine ih (i := i) (h := h) (fun p hp => ?_) ?_
        · have := h1 (E :: p) (List.cons_prefix_cons.2 ⟨rfl, hp⟩)
          rw [count_E, List.count_cons_self] at this
          omega
        · rw [count_E, List.count_cons_self] at h2
          omega

/-- The number of slots present at the beginning. -/
def d₀ (ν δ : ℕ → ℕ) (n : ℕ) : ℕ := ν 0 + ∑ j ∈ range n, (ν (j + 1) - δ (j + 1))

lemma NuPath.fit (hδ : ∀ i, 1 ≤ i → i ≤ n → δ i ≤ ν i) (a : NuPath ν n) :
    Fit δ a.steps 0 (d₀ ν δ n) := by
  have hs : ∀ m ≤ n, ∑ j ∈ range (m + 1), ν j =
      ν 0 + ∑ j ∈ range m, (ν (j + 1) - δ (j + 1)) + ∑ j ∈ range m, δ (j + 1) := fun m hm => by
    rw [sum_range_succ', add_comm, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have := hδ (j + 1) (by omega) (by have := mem_range.1 hj; omega)
    omega
  refine fit_of_prefix (fun p hp => ?_) ?_
  · have hm : p.count N ≤ n := a.north ▸ hp.sublist.count_le N
    refine (a.above p hp).trans ?_
    rw [hs _ hm]
    simp only [zero_add, d₀]
    have := sum_le_sum_of_subset (f := fun j => ν (j + 1) - δ (j + 1)) (range_mono hm)
    omega
  · rw [a.east, a.north, hs n le_rfl]
    simp [d₀]

lemma Rot.nu {a : NuPath ν n} (hr : Rot δ a.steps w') : ∃ b : NuPath ν n, b.steps = w' := by
  refine ⟨⟨w', (hr.count N).trans a.north, (hr.count E).trans a.east, fun p hp => ?_⟩, rfl⟩
  obtain ⟨A, D, B, h1, rfl, -, -⟩ := hr
  obtain ⟨q, hq, h2, h3⟩ : ∃ q, q <+: a.steps ∧ q.count N = p.count N ∧ p.count E ≤ q.count E := by
    rw [h1]
    obtain ⟨t, ht⟩ := hp
    rcases List.append_eq_append_iff.1 ht with ⟨c, rfl, -⟩ | ⟨c, rfl, hc⟩
    · exact ⟨p, by simp [List.append_assoc], rfl, le_rfl⟩
    · rcases List.append_eq_append_iff.1 hc with ⟨e, rfl, he⟩ | ⟨e, rfl, -⟩
      · cases e with
        | nil => exact ⟨A ++ E :: D, ⟨B, by simp⟩, by simp, by simp⟩
        | cons x e =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨A ++ E :: (D ++ e), ⟨t, by simp⟩, by simp, by simp; omega⟩
      · exact ⟨A ++ E :: c, ⟨e ++ B, by simp⟩, by simp, by simp⟩
  exact h3.trans (h2 ▸ a.above q hq)

lemma lift_reach {a : NuPath ν n} (h : ReflTransGen (Rot δ) a.steps w') :
    ∃ b : NuPath ν n, b.steps = w' ∧ GTam δ a b := by
  induction h with
  | refl => exact ⟨a, rfl, .refl⟩
  | tail _ hr ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    obtain ⟨c, rfl⟩ := hr.nu
    exact ⟨c, rfl, hb.tail hr⟩

/-- The greedy order is the order `Rel` on codes. -/
theorem gtam_iff (hδ : ∀ i, 1 ≤ i → i ≤ n → δ i ≤ ν i) (a b : NuPath ν n) :
    GTam δ a b ↔ Rel (top δ (d₀ ν δ n)) n (code δ (d₀ ν δ n) a.steps)
      (code δ (d₀ ν δ n) b.steps) := by
  constructor
  · intro h
    exact (rel_of_reach (h.lift NuPath.steps fun _ _ h => h) (a.fit hδ) a.north).1
  · intro h
    obtain ⟨c, hc, h'⟩ := lift_reach (reach_of_rel (a.fit hδ) a.north (b.fit hδ) b.north h)
    obtain rfl : c = b := NuPath.ext hc
    exact h'

/-- **The greedy alt `ν`-Tamari posets are join-semilattices** (conjectured by Chenevière, after
Proposition 7.2.7 of his thesis), for every path `ν` and every increment vector `δ ≤ ν`. -/
theorem greedy_joinSemilattice (hδ : ∀ i, 1 ≤ i → i ≤ n → δ i ≤ ν i) :
    ∃ L : SemilatticeSup (NuPath ν n), ∀ a b, L.le a b ↔ GTam δ a b := by
  have hv : ∀ a : NuPath ν n, Valid (top δ (d₀ ν δ n)) n (code δ (d₀ ν δ n) a.steps) :=
    fun a => code_valid (a.fit hδ) a.north
  have hj : ∀ a b : NuPath ν n, ∃ c : NuPath ν n, GTam δ a c ∧ GTam δ b c ∧
      ∀ e, GTam δ a e → GTam δ b e → GTam δ c e := by
    intro a b
    obtain ⟨w, h1, h2, h3⟩ := code_surj (join_valid (T := top δ (d₀ ν δ n)) (n := n)
      (a := code δ (d₀ ν δ n) a.steps) (b := code δ (d₀ ν δ n) b.steps))
    obtain ⟨c, rfl, hc⟩ := lift_reach (reach_of_rel (a.fit hδ) a.north h1 h2
      (h3 ▸ fun x => (join_mem x).1))
    refine ⟨c, hc, (gtam_iff hδ _ _).2 (h3 ▸ fun x => (join_mem x).2), fun e h4 h5 => ?_⟩
    rw [gtam_iff hδ] at h4 h5 ⊢
    rw [h3]
    exact join_least (hv a) (hv b) h4 h5
  choose s h1 h2 h3 using hj
  exact ⟨{ le := GTam δ
           le_refl := fun _ => .refl
           le_trans := fun _ _ _ => ReflTransGen.trans
           le_antisymm := fun a b h h' => by
             rw [gtam_iff hδ] at h h'
             exact NuPath.ext (code_inj (a.fit hδ) (b.fit hδ) (a.north.trans b.north.symm)
               (h.antisymm (hv a) (hv b) h'))
           sup := s
           le_sup_left := h1
           le_sup_right := h2
           sup_le := fun _ _ _ => h3 _ _ _ }, fun _ _ => Iff.rfl⟩

end Greedy
