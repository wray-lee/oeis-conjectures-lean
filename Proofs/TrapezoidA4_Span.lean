import Proofs.TrapezoidA4_Defs
import Proofs.TrapezoidA4_Sound
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
From one-parameter toggle families to integer combinations of antichain toggles.
Every well-formed family sums, over its parameter, to a single guarded affine weight.
-/

namespace TrapezoidA4

open scoped BigOperators

/-! ### Integer combinations of antichain toggles -/

/-- The statistic is a fixed integer combination of antichain toggles on all ideal profiles. -/
def ToggleSpan (b : ℕ) (f : (Fin 4 → ℕ) → ℤ) : Prop :=
  ∃ c : Finset (TrapElem 4 b) → ℤ, ∀ p, IsIdealProfile b p →
    f p = ∑ A ∈ (Finset.univ : Finset (Finset (TrapElem 4 b))).filter IsAntichain, c A * tdiff p A

namespace ToggleSpan

variable {b : ℕ} {f g : (Fin 4 → ℕ) → ℤ}

theorem congr (hf : ToggleSpan b f) (h : ∀ p, IsIdealProfile b p → g p = f p) :
    ToggleSpan b g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun p hp => (h p hp).trans (hc p hp)⟩

theorem zero : ToggleSpan b fun _ => 0 := ⟨fun _ => 0, fun p _ => by simp⟩

theorem add (hf : ToggleSpan b f) (hg : ToggleSpan b g) : ToggleSpan b fun p => f p + g p := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun A => c A + d A, fun p hp => ?_⟩
  simp only [hc p hp, hd p hp, add_mul, Finset.sum_add_distrib]

theorem mul (s : ℤ) (hf : ToggleSpan b f) : ToggleSpan b fun p => s * f p := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun A => s * c A, fun p hp => ?_⟩
  simp only [hc p hp, Finset.mul_sum, mul_assoc]

theorem single {A : Finset (TrapElem 4 b)} (hA : IsAntichain A) :
    ToggleSpan b fun p => tdiff p A := by
  refine ⟨fun A' => if A' = A then 1 else 0, fun p _ => ?_⟩
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩)]

theorem sum {ι : Type*} (S : Finset ι) {F : ι → (Fin 4 → ℕ) → ℤ}
    (h : ∀ i ∈ S, ToggleSpan b (F i)) : ToggleSpan b fun p => ∑ i ∈ S, F i p := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end ToggleSpan

/-! ### Hits of a family -/

/-- Engine state of a profile. -/
def X (b : ℕ) (p : Fin 4 → ℕ) : ℕ → ℕ := St (p 0) (p 1) (p 2) (p 3) (b + 3)

/-- Every listed cell `(r, t + o)` is the corner of its row (`e = 1`: last cell of the ideal,
`e = 0`: first cell outside) and satisfies the neighbour condition. -/
def Hit (x : ℕ → ℕ) (e t : ℕ) (cs : List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ cs, x c.1 + c.1 = t + c.2 + e ∧ evalCNF x (sideC e c.1) = true

instance (x : ℕ → ℕ) (e t : ℕ) (cs : List (ℕ × ℕ)) : Decidable (Hit x e t cs) :=
  inferInstanceAs (Decidable (∀ c ∈ cs, _))

theorem evalCNF_cons (x : ℕ → ℕ) (d : List Atom) (c : List (List Atom)) :
    evalCNF x (d :: c) = true ↔ d.any (Atom.eval x) = true ∧ evalCNF x c = true := by
  simp only [evalCNF, List.all_cons, Bool.and_eq_true]

theorem evalCNF_append (x : ℕ → ℕ) (c d : List (List Atom)) :
    evalCNF x (c ++ d) = true ↔ evalCNF x c = true ∧ evalCNF x d = true := by
  simp only [evalCNF, List.all_append, Bool.and_eq_true]

theorem any_single (x : ℕ → ℕ) (a : Atom) :
    [a].any (Atom.eval x) = true ↔ x a.i + a.k ≤ x a.j + a.l := by
  simp [Atom.eval]

theorem pinC_iff {x : ℕ → ℕ} {e t : ℕ} (cs : List (ℕ × ℕ)) (q : ℕ × ℕ)
    (hq : x q.1 + q.1 = t + q.2 + e) :
    evalCNF x (pinC e q cs) = true ↔ Hit x e t cs := by
  induction cs generalizing q with
  | nil => simp [pinC, Hit, evalCNF]
  | cons c cs ih =>
    rw [pinC, evalCNF_cons, evalCNF_cons, evalCNF_append, any_single, any_single]
    simp only [Hit, List.forall_mem_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hc : x c.1 + c.1 = t + c.2 + e := by omega
      exact ⟨⟨hc, h3⟩, (ih c hc).1 h4⟩
    · rintro ⟨⟨hc, h3⟩, h4⟩
      exact ⟨by omega, by omega, h3, (ih c hc).2 h4⟩

/-- All cells of a family, last row first. -/
def Fam.cells (f : Fam) : List (ℕ × ℕ) := (f.last, 0) :: f.rest

/-- The parameter lies in the range of the family. -/
def Fam.inRange (f : Fam) (x : ℕ → ℕ) (t : ℕ) : Prop :=
  x f.lo.u + f.lo.k ≤ t + f.lo.l ∧ t + f.hi.k ≤ x f.hi.u + f.hi.l

instance (f : Fam) (x : ℕ → ℕ) (t : ℕ) : Decidable (f.inRange x t) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem anchor_mem (f : Fam) (u : ℕ) : f.anchor u ∈ f.cells := by
  unfold Fam.anchor Fam.first Fam.cells
  split_ifs
  · rcases f.rest.eq_nil_or_concat with h | ⟨l, a, h⟩
    · rw [h]; simp
    · rw [h]; simp
  · simp

theorem cnf_iff (f : Fam) (x : ℕ → ℕ) {e : ℕ} (hl : 1 ≤ f.last) (he : e ≤ 1) :
    evalCNF x (f.cnf e) = true ↔
      f.inRange x (x f.last + f.last - e) ∧ Hit x e (x f.last + f.last - e) f.cells := by
  have ht : x f.last + f.last = (x f.last + f.last - e) + 0 + e := by omega
  generalize x f.last + f.last - e = t at ht
  have hanchor : Hit x e t f.cells → ∀ u, x (f.anchor u).1 + (f.anchor u).1 =
      t + (f.anchor u).2 + e := fun h u => (h _ (anchor_mem f u)).1
  have hcells : Hit x e t f.cells ↔
      evalCNF x (sideC e f.last ++ pinC e (f.last, 0) f.rest) = true := by
    rw [evalCNF_append, pinC_iff f.rest (f.last, 0) ht]
    simp only [Hit, Fam.cells, List.forall_mem_cons]
    exact and_congr_left fun _ => and_iff_right ht
  rw [Fam.cnf, evalCNF_cons, evalCNF_cons, ← hcells, Fam.loC, Fam.hiC, any_single, any_single]
  dsimp only [Fam.inRange]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have a1 := hanchor h3 f.lo.u
    have a2 := hanchor h3 f.hi.u
    exact ⟨⟨by omega, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have a1 := hanchor h3 f.lo.u
    have a2 := hanchor h3 f.hi.u
    exact ⟨by omega, by omega, h3⟩

/-! ### Well-formed families -/

/-- Rows lie in `1..4`, cells are pairwise incomparable, and the range keeps every cell inside
`T(4, b)` as soon as `m ≤ b + 3`. -/
def Fam.ok (m : ℕ) (f : Fam) : Bool :=
  (f.cells.all fun c => Nat.ble 1 c.1 && Nat.ble c.1 4 &&
    ((Nat.beq f.lo.u 0 && Nat.ble (c.1 + f.lo.l) (c.2 + f.lo.k)) ||
      (Nat.beq f.lo.u 5 && Nat.ble (c.1 + f.lo.l) (c.2 + f.lo.k + m))) &&
    ((Nat.beq f.hi.u 5 && Nat.ble (f.hi.l + c.2 + c.1) (f.hi.k + 1)) ||
      (Nat.beq f.hi.u 0 && Nat.ble (f.hi.l + c.2 + c.1) (f.hi.k + m + 1)))) &&
  f.cells.all fun c => f.cells.all fun d =>
    (Nat.beq c.1 d.1 && Nat.beq c.2 d.2) || (Nat.ble (c.1 + 1) d.1 && Nat.ble (d.2 + 1) c.2) ||
      (Nat.ble (d.1 + 1) c.1 && Nat.ble (c.2 + 1) d.2)

/-- The cell set of a family at parameter `t`. -/
def Fam.cellSet (b : ℕ) (f : Fam) (t : ℕ) : Finset (TrapElem 4 b) :=
  Finset.univ.filter fun e => (e.row, e.col) ∈ f.cells.map fun c => (c.1, t + c.2)

theorem mem_cellSet {b t : ℕ} {f : Fam} {e : TrapElem 4 b} :
    e ∈ f.cellSet b t ↔ ∃ c ∈ f.cells, e.row = c.1 ∧ e.col = t + c.2 := by
  simp only [Fam.cellSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
    Prod.mk.injEq]
  exact ⟨fun ⟨c, h, h1, h2⟩ => ⟨c, h, h1.symm, h2.symm⟩,
    fun ⟨c, h, h1, h2⟩ => ⟨c, h, h1.symm, h2.symm⟩⟩

theorem ok_valid {m b : ℕ} {f : Fam} (h : f.ok m = true) (hm : m ≤ b + 3) (p : Fin 4 → ℕ) {t : ℕ}
    (ht : f.inRange (X b p) t) {c : ℕ × ℕ} (hc : c ∈ f.cells) :
    (1 ≤ c.1 ∧ c.1 ≤ 4) ∧ c.1 ≤ t + c.2 ∧ t + c.2 ≤ 4 + b - c.1 := by
  rw [Fam.ok, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h1
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
  obtain ⟨t1, t2⟩ := ht
  have x0 : X b p 0 = 0 := rfl
  have x5 : X b p 5 = b + 3 := rfl
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · rcases h3 with ⟨hu, h3⟩ | ⟨hu, h3⟩ <;> rw [hu] at t1 <;> omega
  · rcases h4 with ⟨hu, h4⟩ | ⟨hu, h4⟩ <;> rw [hu] at t2 <;> omega

theorem ok_antichain {m b t : ℕ} {f : Fam} (h : f.ok m = true) :
    IsAntichain (f.cellSet b t) := by
  rw [Fam.ok, Bool.and_eq_true] at h
  have h2 := h.2
  intro x hx y hy hne
  obtain ⟨c, hc, c1, c2⟩ := mem_cellSet.1 hx
  obtain ⟨d, hd, d1, d2⟩ := mem_cellSet.1 hy
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h2 c hc) d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h3
  unfold TrapElem.LE
  rcases h3 with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, h4⟩
  · exfalso
    apply hne
    cases x; cases y
    simp only at c1 c2 d1 d2
    subst c1 c2 d1 d2
    simp [h3, h4]
  · constructor <;> rintro ⟨a1, a2⟩ <;> omega
  · constructor <;> rintro ⟨a1, a2⟩ <;> omega

/-! ### Toggle indicators as hits -/

theorem X_row (b : ℕ) (p : Fin 4 → ℕ) (s : Fin 4) : X b p (s.1 + 1) = p s := by
  fin_cases s <;> rfl

theorem profile_steps {b : ℕ} {p : Fin 4 → ℕ} (hp : IsIdealProfile b p) :
    (p 1 = 0 ∨ p 1 + 1 ≤ p 0) ∧ (p 2 = 0 ∨ p 2 + 1 ≤ p 1) ∧ (p 3 = 0 ∨ p 3 + 1 ≤ p 2) := by
  have h0 := hp.2 0
  have h1 := hp.2 1
  have h2 := hp.2 2
  change p 1 > 0 → p 0 ≥ p 1 + 1 at h0
  change p 2 > 0 → p 1 ≥ p 2 + 1 at h1
  change p 3 > 0 → p 2 ≥ p 3 + 1 at h2
  omega

theorem profile_bounds {b : ℕ} (hb : 4 ≤ b) {p : Fin 4 → ℕ} (hp : IsIdealProfile b p) :
    p 0 ≤ b + 3 ∧ p 1 + 2 ≤ b + 3 ∧ p 2 + 4 ≤ b + 3 ∧ p 3 + 6 ≤ b + 3 := by
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h2 := hp.1 2
  have h3 := hp.1 3
  change p 0 ≤ 5 + b - 2 * 1 at h0
  change p 1 ≤ 5 + b - 2 * 2 at h1
  change p 2 ≤ 5 + b - 2 * 3 at h2
  change p 3 ≤ 5 + b - 2 * 4 at h3
  omega

theorem forall_fin4 {P : Fin 4 → Prop} : (∀ s, P s) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ s
    fin_cases s <;> assumption

theorem minus_cell {b : ℕ} {p : Fin 4 → ℕ} (hp : IsIdealProfile b p) {r c : ℕ}
    (h1 : 1 ≤ r) (h4 : r ≤ 4) (hc : r ≤ c) :
    (p ⟨r - 1, by omega⟩ = c - r + 1 ∧
      ∀ s : Fin 4, r < s.1 + 1 → c ≥ s.1 + 1 → p s ≤ c - (s.1 + 1)) ↔
    X b p r + r = c + 1 ∧ evalCNF (X b p) (sideC 1 r) = true := by
  have hs := profile_steps hp
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [forall_fin4]
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [sideC, evalCNF, Atom.eval, X, St, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_true, Bool.or_eq_true, Nat.ble_eq, ite_true,
      Nat.reduceEqDiff, ite_false, Nat.reduceAdd, Nat.reduceSub, e0, e1, e2, e3, Fin.mk_zero,
      Fin.mk_one, Fin.reduceFinMk, and_true] <;>
    omega

theorem plus_cell {b : ℕ} {p : Fin 4 → ℕ} (hp : IsIdealProfile b p) {r c : ℕ}
    (h1 : 1 ≤ r) (h4 : r ≤ 4) (hc : r ≤ c) :
    (p ⟨r - 1, by omega⟩ = c - r ∧
      ∀ t : Fin 4, t.1 + 1 < r → p t ≥ c - (t.1 + 1) + 1) ↔
    X b p r + r = c + 0 ∧ evalCNF (X b p) (sideC 0 r) = true := by
  have hs := profile_steps hp
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [forall_fin4]
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [sideC, evalCNF, Atom.eval, X, St, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_true, Bool.or_eq_true, Nat.ble_eq, ite_true,
      Nat.reduceEqDiff, ite_false, Nat.reduceAdd, Nat.reduceSub, e0, e1, e2, e3, Fin.mk_zero,
      Fin.mk_one, Fin.reduceFinMk, zero_ne_one, and_true] <;>
    omega

theorem forall_cellSet {m b : ℕ} {f : Fam} (h : f.ok m = true) (hm : m ≤ b + 3) (p : Fin 4 → ℕ)
    {t : ℕ} (ht : f.inRange (X b p) t) {P : TrapElem 4 b → Prop} {Q : ℕ × ℕ → Prop}
    (hPQ : ∀ e : TrapElem 4 b, ∀ c : ℕ × ℕ, e.row = c.1 → e.col = t + c.2 → (P e ↔ Q c)) :
    (∀ e ∈ f.cellSet b t, P e) ↔ ∀ c ∈ f.cells, Q c := by
  constructor
  · intro H c hc
    obtain ⟨h1, h2, h3⟩ := ok_valid h hm p ht hc
    exact (hPQ ⟨c.1, t + c.2, h1, h2, h3⟩ c rfl rfl).1 (H _ (mem_cellSet.2 ⟨c, hc, rfl, rfl⟩))
  · intro H e he
    obtain ⟨c, hc, h1, h2⟩ := mem_cellSet.1 he
    exact (hPQ e c h1 h2).2 (H c hc)

theorem tminus_cellSet {m b : ℕ} {f : Fam} (h : f.ok m = true) (hm : m ≤ b + 3)
    {p : Fin 4 → ℕ} (hp : IsIdealProfile b p) {t : ℕ} (ht : f.inRange (X b p) t) :
    tminusProfile p (f.cellSet b t) = if Hit (X b p) 1 t f.cells then 1 else 0 := by
  rw [tminusProfile]
  refine if_congr (forall_cellSet h hm p ht fun e c h1 h2 => ?_) rfl rfl
  rw [← h1, ← h2, off]
  exact minus_cell hp e.hrow.1 e.hrow.2 e.hcol.1

theorem tplus_cellSet {m b : ℕ} {f : Fam} (h : f.ok m = true) (hm : m ≤ b + 3)
    {p : Fin 4 → ℕ} (hp : IsIdealProfile b p) {t : ℕ} (ht : f.inRange (X b p) t) :
    tplusProfile p (f.cellSet b t) = if Hit (X b p) 0 t f.cells then 1 else 0 := by
  rw [tplusProfile]
  refine if_congr (forall_cellSet h hm p ht fun e c h1 h2 => ?_) rfl rfl
  rw [← h1, ← h2, off]
  exact plus_cell hp e.hrow.1 e.hrow.2 e.hcol.1

/-! ### Collapse of a family -/

/-- Contribution of a family at a state. -/
def Fam.at (f : Fam) (x : ℕ → ℕ) (e : ℕ) : ℤ :=
  if evalCNF x (f.cnf e) = true then (f.aff e 1).val x else 0

theorem aff_val {f : Fam} (h1 : 1 ≤ f.last) (h4 : f.last ≤ 4) (x : ℕ → ℕ) (e : ℕ) (s : ℤ) :
    (f.aff e s).val x = s * (f.w0 + f.wb * x 5 + f.wt * ((x f.last : ℤ) + f.last - e)) := by
  have hr : f.last = 1 ∨ f.last = 2 ∨ f.last = 3 ∨ f.last = 4 := by omega
  rcases hr with h | h | h | h <;> simp [Fam.aff, Aff.val, h] <;> ring

theorem fam_collapse {f : Fam} {x : ℕ → ℕ} {e N : ℕ} (h1 : 1 ≤ f.last) (h4 : f.last ≤ 4)
    (he : e ≤ 1) (hN : x f.last + f.last < N) :
    f.at x e = ∑ t ∈ Finset.range N, if f.inRange x t then
      (f.w0 + f.wb * x 5 + f.wt * t) * (if Hit x e t f.cells then 1 else 0) else 0 := by
  rw [Finset.sum_eq_single (x f.last + f.last - e)]
  · rw [Fam.at]
    by_cases hr : f.inRange x (x f.last + f.last - e)
    · by_cases hh : Hit x e (x f.last + f.last - e) f.cells
      · rw [ite_eq_left ((cnf_iff f x h1 he).2 ⟨hr, hh⟩), ite_eq_left hr, ite_eq_left hh, aff_val h1 h4]
        push_cast [Nat.cast_sub (show e ≤ x f.last + f.last by omega)]
        ring
      · rw [ite_eq_right fun h => hh ((cnf_iff f x h1 he).1 h).2, ite_eq_left hr, ite_eq_right hh, mul_zero]
    · rw [ite_eq_right fun h => hr ((cnf_iff f x h1 he).1 h).1, ite_eq_right hr]
  · intro t _ hne
    rw [ite_eq_right (c := Hit x e t f.cells), mul_zero, ite_self]
    intro h
    have := (h (f.last, 0) (List.mem_cons_self ..)).1
    simp only at this
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem fam_span {m b : ℕ} (hb : 4 ≤ b) (hm : m ≤ b + 3) {f : Fam} (h : f.ok m = true) :
    ToggleSpan b fun p => f.at (X b p) 0 - f.at (X b p) 1 := by
  have hl : 1 ≤ f.last ∧ f.last ≤ 4 := by
    have h' := h
    rw [Fam.ok, Bool.and_eq_true, List.all_eq_true] at h'
    have h1 := h'.1 (f.last, 0) (List.mem_cons_self ..)
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    exact h1.1.1
  have hrange : ∀ p t, f.inRange (X b p) t ↔ f.inRange (X b fun _ => 0) t := by
    intro p t
    have h' := h
    rw [Fam.ok, Bool.and_eq_true, List.all_eq_true] at h'
    have h1 := h'.1 (f.last, 0) (List.mem_cons_self ..)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h1
    have hlo : f.lo.u = 0 ∨ f.lo.u = 5 := h1.1.2.imp And.left And.left
    have hhi : f.hi.u = 5 ∨ f.hi.u = 0 := h1.2.imp And.left And.left
    unfold Fam.inRange
    rcases hlo with h2 | h2 <;> rcases hhi with h3 | h3 <;> rw [h2, h3] <;> exact Iff.rfl
  have key : ToggleSpan b fun p => ∑ t ∈ Finset.range (b + 8),
      if f.inRange (X b fun _ => 0) t then
        (f.w0 + f.wb * ((b + 3 : ℕ) : ℤ) + f.wt * t) * tdiff p (f.cellSet b t) else 0 := by
    refine ToggleSpan.sum _ fun t _ => ?_
    by_cases ht : f.inRange (X b fun _ => 0) t
    · simp only [ite_eq_left ht]
      exact (ToggleSpan.single (ok_antichain h)).mul _
    · simp only [ite_eq_right ht]
      exact ToggleSpan.zero
  refine key.congr fun p hp => ?_
  have hbd := profile_bounds hb hp
  have hstep := profile_steps hp
  have hN : X b p f.last + f.last < b + 8 := by
    have hr : f.last = 1 ∨ f.last = 2 ∨ f.last = 3 ∨ f.last = 4 := by omega
    rcases hr with h1 | h1 | h1 | h1 <;> rw [h1] <;> simp only [X, St] <;> omega
  rw [fam_collapse hl.1 hl.2 (Nat.zero_le 1) hN, fam_collapse hl.1 hl.2 (le_refl 1) hN,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : f.inRange (X b p) t
  · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ((hrange p t).1 ht), tdiff, tplus_cellSet h hm hp ht,
      tminus_cellSet h hm hp ht, ← mul_sub]
    push_cast
    rfl
  · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right fun h' => ht ((hrange p t).2 h'), sub_zero]

/-! ### Lists of families -/

theorem value_append (x : ℕ → ℕ) (s t : List Term) :
    value x (s ++ t) = value x s + value x t := by
  induction s with
  | nil => simp [value]
  | cons a s ih => simp only [List.cons_append, value, ih, add_assoc]

theorem value_neg {l : List Fam} (x : ℕ → ℕ) (e : ℕ) :
    value x (l.map fun f => f.term e (-1)) = -value x (l.map fun f => f.term e 1) := by
  induction l with
  | nil => simp [value]
  | cons f l ih =>
    simp only [List.map_cons, value, ih, neg_add]
    congr 1
    have h1 : evalCNF x (f.term e (-1)).cnf = evalCNF x (f.term e 1).cnf := rfl
    rw [h1]
    cases evalCNF x (f.term e 1).cnf
    · simp
    · simp only [ite_true, Fam.term, Aff.val, Fam.aff]; ring

theorem list_span {m b : ℕ} (hb : 4 ≤ b) (hm : m ≤ b + 3) {l : List Fam}
    (h : l.all (Fam.ok m) = true) :
    ToggleSpan b fun p => value (X b p) (l.map fun f => f.term 0 1) -
      value (X b p) (l.map fun f => f.term 1 1) := by
  induction l with
  | nil => simpa [value] using ToggleSpan.zero
  | cons f l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    refine ((fam_span hb hm h.1).add (ih h.2)).congr fun p _ => ?_
    simp only [List.map_cons, value, Fam.term, Fam.at]
    ring

end TrapezoidA4
