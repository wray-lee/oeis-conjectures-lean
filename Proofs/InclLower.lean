import Proofs.InclDefs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lower bound: walks that cannot be shortened to length `n * (n - 1) - 1`

The vertices are the residues modulo `n`. The walk goes round the cycle `x → x + 1` and then
uses the edges `x → x + 2` once from each of `n - 1` consecutive vertices, with `n - 1`
ordinary steps after each of them.
-/

namespace Incl

variable {n : ℕ}

/-- `k` ordinary steps `x → x + 1`. -/
def ord : ZMod n → ℕ → List (ZMod n)
  | _, 0 => []
  | x, k + 1 => (x + 1) :: ord (x + 1) k

/-- `r` rounds, each with one skip `v → v + 2` and `n - 1` ordinary steps. -/
def rounds : ℕ → ZMod n → List (ZMod n)
  | 0, _ => []
  | r + 1, v => (v + 2) :: (ord (v + 2) (n - 1) ++ rounds r (v + 1))

/-- The number of skip edges in a list of edges. -/
def skips (es : List (ZMod n × ZMod n)) : ℕ := es.countP fun e => decide (e.2 = e.1 + 2)

/-- The edges `es` form a walk from `x` to `y`. -/
def Wk : ZMod n → List (ZMod n × ZMod n) → ZMod n → Prop
  | x, [], y => x = y
  | x, e :: es, y => e.1 = x ∧ Wk e.2 es y

theorem wk_edges (x : ZMod n) (l : List (ZMod n)) : Wk x (edges x l) (wend x l) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => exact ⟨rfl, ih j⟩

theorem wk_append {x y : ZMod n} {a b : List (ZMod n × ZMod n)} (h : Wk x (a ++ b) y) :
    ∃ z, Wk x a z ∧ Wk z b y := by
  induction a generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons e a ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨z, h3, h4⟩ := ih h2
    exact ⟨z, ⟨h1, h3⟩, h4⟩

@[simp] theorem length_ord (x : ZMod n) (k : ℕ) : (ord x k).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [ord, ih]

theorem wend_ord (x : ZMod n) (k : ℕ) : wend x (ord x k) = x + k := by
  induction k generalizing x with
  | zero => simp [ord]
  | succ k ih => rw [ord, wend_cons, ih]; push_cast; ring

theorem mem_edges_ord {x : ZMod n} {k : ℕ} {e : ZMod n × ZMod n}
    (h : e ∈ edges x (ord x k)) : e.2 = e.1 + 1 := by
  induction k generalizing x with
  | zero => simp [ord] at h
  | succ k ih =>
    rw [ord, edges_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact ih h

theorem cast_pred (hn : 2 ≤ n) : ((n - 1 : ℕ) : ZMod n) = -1 := by
  rw [Nat.cast_sub (by omega)]; simp

theorem wend_ord_pred (hn : 2 ≤ n) (v : ZMod n) :
    wend (v + 2) (ord (v + 2) (n - 1)) = v + 1 := by
  rw [wend_ord, cast_pred hn]; ring

theorem length_rounds (hn : 2 ≤ n) (r : ℕ) (v : ZMod n) : (rounds r v).length = r * n := by
  induction r generalizing v with
  | zero => simp [rounds]
  | succ r ih =>
    simp only [rounds, List.length_cons, List.length_append, length_ord, ih, Nat.succ_mul]
    omega

theorem wend_rounds (hn : 2 ≤ n) (r : ℕ) (v : ZMod n) : wend v (rounds r v) = v + r := by
  induction r generalizing v with
  | zero => simp [rounds]
  | succ r ih =>
    rw [rounds, wend_cons, wend_append, wend_ord_pred hn, ih]; push_cast; ring

theorem edges_rounds_succ (hn : 2 ≤ n) (r : ℕ) (v : ZMod n) :
    edges v (rounds (r + 1) v) =
      (v, v + 2) :: (edges (v + 2) (ord (v + 2) (n - 1)) ++ edges (v + 1) (rounds r (v + 1))) := by
  rw [rounds, edges_cons, edges_append, wend_ord_pred hn]

theorem mem_edges_rounds (hn : 2 ≤ n) {r : ℕ} {v : ZMod n} {e : ZMod n × ZMod n}
    (h : e ∈ edges v (rounds r v)) : e.2 = e.1 + 1 ∨ e.2 = e.1 + 2 := by
  induction r generalizing v with
  | zero => simp [rounds] at h
  | succ r ih =>
    rw [edges_rounds_succ hn, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Or.inr rfl
    · exact Or.inl (mem_edges_ord h)
    · exact ih h

theorem one_ne_two (hn : 2 ≤ n) : (1 : ZMod n) ≠ 2 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by
    have : (2 : ZMod n) - 1 = 0 := by rw [← h]; ring
    push_cast
    calc (1 : ZMod n) = 2 - 1 := by ring
      _ = 0 := this
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd one_pos h1
  omega

theorem skips_eq_zero (hn : 2 ≤ n) {es : List (ZMod n × ZMod n)}
    (h : ∀ e ∈ es, e.2 = e.1 + 1) : skips es = 0 := by
  rw [skips, List.countP_eq_zero]
  intro e he h2
  have h3 := of_decide_eq_true h2
  rw [h e he] at h3
  exact one_ne_two hn (add_left_cancel h3)

theorem skips_append (a b : List (ZMod n × ZMod n)) : skips (a ++ b) = skips a + skips b :=
  List.countP_append

theorem skips_cons_skip (v : ZMod n) (es : List (ZMod n × ZMod n)) :
    skips ((v, v + 2) :: es) = skips es + 1 := by
  simp [skips]

/-- Every step moves by 1, and every skip by 1 more. -/
theorem displacement (hn : 2 ≤ n) {x y : ZMod n} {es : List (ZMod n × ZMod n)}
    (hw : Wk x es y) (h : ∀ e ∈ es, e.2 = e.1 + 1 ∨ e.2 = e.1 + 2) :
    y = x + es.length + skips es := by
  induction es generalizing x with
  | nil => rw [← (hw : x = y)]; simp [skips]
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := hw
    have h3 := ih h2 fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have hc : skips (e :: es) = skips es + if e.2 = e.1 + 2 then 1 else 0 := by
      simp [skips, List.countP_cons]
    rw [h3, hc, List.length_cons]
    rcases h e List.mem_cons_self with h4 | h4
    · have h5 : ¬ e.2 = e.1 + 2 := by
        rw [h4]; exact fun h6 => one_ne_two hn (add_left_cancel h6)
      rw [if_neg h5, h4, h1]; push_cast; ring
    · rw [if_pos h4, h4, h1]; push_cast; ring

theorem skips_rounds (hn : 2 ≤ n) (r : ℕ) (v : ZMod n) : skips (edges v (rounds r v)) = r := by
  induction r generalizing v with
  | zero => simp [rounds, skips]
  | succ r ih =>
    rw [edges_rounds_succ hn, skips_cons_skip, skips_append,
      skips_eq_zero hn fun e he => mem_edges_ord he, ih]
    omega

theorem skips_le {a b : List (ZMod n × ZMod n)} (h : a.Sublist b) : skips a ≤ skips b :=
  h.countP_le

/-- A subwalk of the rounds that uses all skips and has the same end is the whole walk. -/
theorem rounds_rigid (hn : 2 ≤ n) (r : ℕ) (v x : ZMod n) (es : List (ZMod n × ZMod n))
    (hs : es.Sublist (edges v (rounds r v))) (hw : Wk x es (v + r)) (hc : skips es = r) :
    r * n ≤ es.length ∧ x = v := by
  induction r generalizing v x es with
  | zero =>
    have h0 : es = [] := by simpa [rounds] using hs
    subst h0
    have h1 : x = v + ((0 : ℕ) : ZMod n) := hw
    exact ⟨by simp, by simpa using h1⟩
  | succ r ih =>
    rw [edges_rounds_succ hn] at hs
    have hord : skips (edges (v + 2) (ord (v + 2) (n - 1))) = 0 :=
      skips_eq_zero hn fun e he => mem_edges_ord he
    rcases List.sublist_cons_iff.mp hs with h | ⟨es', rfl, h⟩
    · have h1 := skips_le h
      rw [skips_append, hord, skips_rounds hn] at h1
      omega
    · obtain ⟨hx, hw'⟩ := hw
      obtain ⟨o, rest, rfl, ho, hrest⟩ := List.sublist_append_iff.mp h
      obtain ⟨z, hz1, hz2⟩ := wk_append hw'
      have ho0 : skips o = 0 := by have := skips_le ho; omega
      rw [skips_cons_skip, skips_append, ho0] at hc
      have hend : v + ((r + 1 : ℕ) : ZMod n) = v + 1 + (r : ZMod n) := by push_cast; ring
      rw [hend] at hz2
      obtain ⟨h2, h3⟩ := ih (v + 1) z rest hrest hz2 (by omega)
      have h4 := displacement hn hz1 fun e he => Or.inl (mem_edges_ord (ho.subset he))
      have h5 : ((o.length + 1 : ℕ) : ZMod n) = 0 := by
        rw [h3, ho0] at h4
        have h6 : v + 1 = v + 1 + ((o.length : ZMod n) + 1) := by
          calc v + 1 = v + 2 + (o.length : ZMod n) + ((0 : ℕ) : ZMod n) := h4
            _ = _ := by push_cast; ring
        push_cast
        exact (left_eq_add.mp h6)
      rw [ZMod.natCast_eq_zero_iff] at h5
      have h7 := Nat.le_of_dvd (by omega) h5
      refine ⟨?_, hx.symm⟩
      rw [List.length_cons, List.length_append, Nat.succ_mul]
      omega

theorem natCast_mul_pred_sub_one (hn : 2 ≤ n) : ((n * (n - 1) - 1 : ℕ) : ZMod n) = -1 := by
  have h : 1 ≤ n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.cast_sub h]; simp

theorem not_shortens_zmod (hn : 2 ≤ n) {d : ℕ} (hd : 1 ≤ d) :
    ¬ Shortens (ZMod n) (n * (n - 1) - 1 + d) (n * (n - 1) - 1) := by
  intro H
  have hs := natCast_mul_pred_sub_one hn
  by_cases hdvd : n ∣ d
  · obtain ⟨a, rfl⟩ := hdvd
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp at hd
      · exact h
    have hna : n ≤ n * a := Nat.le_mul_of_pos_right n ha
    have hq : 1 ≤ n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have hstart : wend (0 : ZMod n) (ord 0 (n * a - 1)) = -1 := by
      rw [wend_ord, Nat.cast_sub (by omega)]; simp
    obtain ⟨l', hl, hend, hsub⟩ := H 0 (ord 0 (n * a - 1) ++ rounds (n - 1) (-1)) (by
      rw [List.length_append, length_ord, length_rounds hn, Nat.mul_comm (n - 1) n]; omega)
    rw [edges_append, hstart] at hsub
    rw [wend_append, hstart, wend_rounds hn] at hend
    have hw := wk_edges (0 : ZMod n) l'
    have hlen : (edges (0 : ZMod n) l').length = n * (n - 1) - 1 := by rw [length_edges, hl]
    rw [hend] at hw
    have hord : skips (edges (0 : ZMod n) (ord 0 (n * a - 1))) = 0 :=
      skips_eq_zero hn fun e he => mem_edges_ord he
    have hle := skips_le hsub
    rw [skips_append, hord, skips_rounds hn] at hle
    have hdisp := displacement hn hw fun e he => by
      rcases List.mem_append.mp (hsub.subset he) with h | h
      · exact Or.inl (mem_edges_ord h)
      · exact mem_edges_rounds hn h
    have hk : skips (edges (0 : ZMod n) l') = n - 1 := by
      rw [hlen, hs, cast_pred hn] at hdisp
      have h1 : ((skips (edges (0 : ZMod n) l') + 1 : ℕ) : ZMod n) = 0 := by
        push_cast
        have h2 : (skips (edges (0 : ZMod n) l') : ZMod n) = -1 + -1 + 1 := by
          rw [hdisp]; ring
        rw [h2]; ring
      rw [ZMod.natCast_eq_zero_iff] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    obtain ⟨o, rest, he, ho, hrest⟩ := List.sublist_append_iff.mp hsub
    rw [he] at hw hk hlen
    obtain ⟨z, -, hz⟩ := wk_append hw
    have ho0 : skips o = 0 := by have := skips_le ho; omega
    rw [skips_append, ho0] at hk
    have hfin := (rounds_rigid hn (n - 1) (-1) z rest hrest hz (by omega)).1
    rw [List.length_append] at hlen
    rw [Nat.mul_comm] at hfin
    omega
  · obtain ⟨l', hl, hend, hsub⟩ := H 0 (ord 0 (n * (n - 1) - 1 + d)) (length_ord _ _)
    have hw := wk_edges (0 : ZMod n) l'
    have h1 := displacement hn hw fun e he => Or.inl (mem_edges_ord (hsub.subset he))
    rw [skips_eq_zero hn fun e he => mem_edges_ord (hsub.subset he), length_edges, hl, hend,
      wend_ord] at h1
    apply hdvd
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at h1
    have h2 : (0 : ZMod n) + (((n * (n - 1) - 1 : ℕ) : ZMod n) + (d : ZMod n)) =
        0 + ((n * (n - 1) - 1 : ℕ) : ZMod n) + 0 := h1
    have h3 : ((n * (n - 1) - 1 : ℕ) : ZMod n) + (d : ZMod n) =
        ((n * (n - 1) - 1 : ℕ) : ZMod n) + 0 := by simpa using h2
    exact add_left_cancel h3

/-- No `d ≥ 1` lets every walk of length `n(n-1)-1+d` be shortened to length `n(n-1)-1`. -/
theorem not_shortens {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ¬ Shortens (Fin n) (n * (n - 1) - 1 + d) (n * (n - 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact not_shortens_zmod (n := m + 1) hn hd

end Incl
