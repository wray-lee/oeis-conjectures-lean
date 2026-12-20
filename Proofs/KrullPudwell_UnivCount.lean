import Proofs.KrullPudwell_Defs
import Mathlib.Tactic.Ring

/-!
# Recursive pattern counts, sandwich identities, and adjacent-swap lemmas

Provides recursive formulations of `occ1423` and its auxiliary sub-pattern
counts (`c312`, `c12`, `c12W`), together with general sandwich decompositions
for `P ++ W ++ Q` when `P, Q < W` and exact adjacent-swap formulas when the
swapped pair `(x, y)` brackets all entries of the surrounding word.
-/

namespace KrullPudwell

/-- Every element of `A` is strictly smaller than every element of `B`. -/
def AllLt (A B : List ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ B, x < y

theorem AllLt.reverse_left {A B : List ℕ} (h : AllLt A B) : AllLt A.reverse B :=
  fun x hx y hy => h x (List.mem_reverse.mp hx) y hy

theorem AllLt.reverse_right {A B : List ℕ} (h : AllLt A B) : AllLt A B.reverse :=
  fun x hx y hy => h x hx y (List.mem_reverse.mp hy)

theorem AllLt.append_left {A₁ A₂ B : List ℕ} (h₁ : AllLt A₁ B) (h₂ : AllLt A₂ B) :
    AllLt (A₁ ++ A₂) B := by
  intro x hx y hy
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx y hy
  · exact h₂ x hx y hy

theorem AllLt.append_right {A B₁ B₂ : List ℕ} (h₁ : AllLt A B₁) (h₂ : AllLt A B₂) :
    AllLt A (B₁ ++ B₂) := by
  intro x hx y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h₁ x hx y hy
  · exact h₂ x hx y hy

theorem AllLt.perm_left {A A' B : List ℕ} (hp : A.Perm A') (h : AllLt A B) : AllLt A' B :=
  fun x hx y hy => h x (hp.mem_iff.mpr hx) y hy

theorem AllLt.perm_right {A B B' : List ℕ} (hp : B.Perm B') (h : AllLt A B) : AllLt A B' :=
  fun x hx y hy => h x hx y (hp.mem_iff.mpr hy)

/-! ## Recursive pattern counters -/

def cGt (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => cGt lo ds + if lo < d then 1 else 0

def cBtwn (lo hi : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => cBtwn lo hi ds + if lo < d ∧ d < hi then 1 else 0

def c12 : List ℕ → ℕ
  | [] => 0
  | c :: cs => c12 cs + cGt c cs

def c12Lt (hi : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c12Lt hi cs + if c < hi then cBtwn c hi cs else 0

def c12Gt (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c12Gt lo cs + if lo < c then cGt c cs else 0

def c12Btwn (lo hi : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c12Btwn lo hi cs + if lo < c ∧ c < hi then cBtwn c hi cs else 0

def c312 : List ℕ → ℕ
  | [] => 0
  | b :: bs => c312 bs + c12Lt b bs

def c312Gt (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => c312Gt lo bs + if lo < b then c12Btwn lo b bs else 0

def c1423 : List ℕ → ℕ
  | [] => 0
  | a :: as => c1423 as + c312Gt a as

def c12W : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | x :: xs, q => c12Gt x q + c12W xs q

/-! ## Equivalence between `occ1423` and `c1423` -/

private theorem cBtwn_sublistsLen (f : ℕ → ℕ) (a b c : ℕ) (l : List ℕ) :
    (l.sublistsLen 1).countP
        (fun q => decide (a < c ∧ c < f (q.getD 0 0) ∧ f (q.getD 0 0) < b)) =
      if a < c ∧ c < b then cBtwn c b (l.map f) else 0 := by
  induction l with
  | nil => simp [cBtwn]
  | cons d ds ih =>
    rw [List.sublistsLen_succ_cons, List.countP_append, ih]
    simp [cBtwn, List.getD, List.countP_cons]
    split_ifs <;> simp_all <;> omega

private theorem c12Btwn_sublistsLen (f : ℕ → ℕ) (a b : ℕ) (l : List ℕ) :
    (l.sublistsLen 2).countP
        (fun q => decide (a < f (q.getD 0 0) ∧ f (q.getD 0 0) < f (q.getD 1 0) ∧
          f (q.getD 1 0) < b)) =
      if a < b then c12Btwn a b (l.map f) else 0 := by
  induction l with
  | nil => simp [c12Btwn]
  | cons c cs ih =>
    rw [List.sublistsLen_succ_cons, List.countP_append, ih, List.countP_map]
    have h := cBtwn_sublistsLen f a b (f c) cs
    refine (congrArg (_ + ·) h).trans ?_
    rw [List.map_cons, c12Btwn]
    split_ifs <;> omega

private theorem c312Gt_sublistsLen (f : ℕ → ℕ) (a : ℕ) (l : List ℕ) :
    (l.sublistsLen 3).countP
        (fun q => decide (a < f (q.getD 1 0) ∧ f (q.getD 1 0) < f (q.getD 2 0) ∧
          f (q.getD 2 0) < f (q.getD 0 0))) =
      c312Gt a (l.map f) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.sublistsLen_succ_cons, List.countP_append, ih, List.countP_map, List.map_cons, c312Gt]
    exact congrArg (_ + ·) (c12Btwn_sublistsLen f a (f b) bs)

private theorem c1423_sublistsLen (f : ℕ → ℕ) (l : List ℕ) :
    (l.sublistsLen 4).countP
        (fun q => decide (f (q.getD 0 0) < f (q.getD 2 0) ∧
          f (q.getD 2 0) < f (q.getD 3 0) ∧ f (q.getD 3 0) < f (q.getD 1 0))) =
      c1423 (l.map f) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.sublistsLen_succ_cons, List.countP_append, ih, List.countP_map, List.map_cons, c1423]
    exact congrArg (_ + ·) (c312Gt_sublistsLen f (f a) as)

theorem occ1423_eq_c1423 (w : List ℕ) : occ1423 w = c1423 w := by
  refine (c1423_sublistsLen (fun i => w.getD i 0) (List.range w.length)).trans (congrArg c1423 ?_)
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp [List.getD, hi']

/-! ## Basic linear and permutation lemmas -/

theorem cGt_append (lo : ℕ) (u v : List ℕ) : cGt lo (u ++ v) = cGt lo u + cGt lo v := by
  induction u with
  | nil => simp [cGt]
  | cons x xs ih => simp [cGt, ih]; omega

theorem cBtwn_append (lo hi : ℕ) (u v : List ℕ) :
    cBtwn lo hi (u ++ v) = cBtwn lo hi u + cBtwn lo hi v := by
  induction u with
  | nil => simp [cBtwn]
  | cons x xs ih => simp [cBtwn, ih]; omega

theorem cGt_perm {u v : List ℕ} (hp : u.Perm v) (lo : ℕ) : cGt lo u = cGt lo v := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [cGt, ih]
  | swap x y l => simp [cGt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem cBtwn_perm {u v : List ℕ} (hp : u.Perm v) (lo hi : ℕ) :
    cBtwn lo hi u = cBtwn lo hi v := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [cBtwn, ih]
  | swap x y l => simp [cBtwn]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem c12W_perm_left {u v q : List ℕ} (hp : u.Perm v) : c12W u q = c12W v q := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [c12W, ih]
  | swap x y l => simp [c12W]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem cGt_eq_zero {lo : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x ≤ lo) : cGt lo u = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≤ lo := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≤ lo := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [cGt, ih hxs, Nat.not_lt.mpr hx]

theorem cGt_eq_length {lo : ℕ} {u : List ℕ} (h : ∀ x ∈ u, lo < x) : cGt lo u = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : lo < x := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, lo < y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [cGt, ih hxs, hx]

theorem cBtwn_eq_zero_of_ge {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, hi ≤ x) :
    cBtwn lo hi u = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : hi ≤ x := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, hi ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [cBtwn, ih hxs]; omega

theorem cBtwn_eq_zero_of_le {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x ≤ lo) :
    cBtwn lo hi u = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≤ lo := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≤ lo := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [cBtwn, ih hxs]; omega

theorem cBtwn_eq_cGt {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x < hi) :
    cBtwn lo hi u = cGt lo u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < hi := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < hi := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [cBtwn, cGt, ih hxs, hx]

theorem cBtwn_eq_length {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, lo < x ∧ x < hi) :
    cBtwn lo hi u = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, lo < y ∧ y < hi := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [cBtwn, ih hxs, hx]

theorem c12Lt_eq_zero {hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, hi ≤ x) : c12Lt hi u = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : hi ≤ x := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, hi ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12Lt, ih hxs, Nat.not_lt.mpr hx]

theorem c12Gt_eq_zero {lo : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x ≤ lo) : c12Gt lo u = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≤ lo := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≤ lo := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12Gt, ih hxs, Nat.not_lt.mpr hx]

theorem c12Btwn_eq_zero_of_ge {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, hi ≤ x) :
    c12Btwn lo hi u = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : hi ≤ x := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, hi ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12Btwn, ih hxs]; omega

theorem c12Btwn_eq_zero_of_le {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x ≤ lo) :
    c12Btwn lo hi u = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≤ lo := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≤ lo := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12Btwn, ih hxs]; omega

theorem c12Lt_eq_c12 {hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x < hi) : c12Lt hi u = c12 u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < hi := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < hi := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12Lt, c12, ih hxs, hx, cBtwn_eq_cGt hxs]

theorem c12Btwn_eq_c12Lt {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, lo < x) :
    c12Btwn lo hi u = c12Lt hi u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : lo < x := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, lo < y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12Btwn, c12Lt, ih hxs, hx]

theorem c12Btwn_eq_c12Gt {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x < hi) :
    c12Btwn lo hi u = c12Gt lo u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < hi := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < hi := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12Btwn, c12Gt, ih hxs, hx, cBtwn_eq_cGt hxs]

theorem c12Btwn_eq_c12 {lo hi : ℕ} {u : List ℕ} (h : ∀ x ∈ u, lo < x ∧ x < hi) :
    c12Btwn lo hi u = c12 u := by
  rw [c12Btwn_eq_c12Lt (fun x hx => (h x hx).1), c12Lt_eq_c12 (fun x hx => (h x hx).2)]

theorem c312Gt_eq_zero {lo : ℕ} {u : List ℕ} (h : ∀ x ∈ u, x ≤ lo) : c312Gt lo u = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≤ lo := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≤ lo := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c312Gt, ih hxs, Nat.not_lt.mpr hx]

/-! ## Skipping elements above upper bound or below lower bound -/

theorem c12Lt_skip_mid {hi : ℕ} {A W B : List ℕ} (hW : ∀ w ∈ W, hi ≤ w) :
    c12Lt hi (A ++ W ++ B) = c12Lt hi (A ++ B) := by
  induction A with
  | nil =>
    simp only [List.nil_append]
    induction W with
    | nil => rfl
    | cons w ws ihw =>
      have hw : hi ≤ w := hW w List.mem_cons_self
      have hws : ∀ z ∈ ws, hi ≤ z := fun z hz => hW z (List.mem_cons_of_mem _ hz)
      simp [c12Lt, ihw hws, Nat.not_lt.mpr hw]
  | cons a as iha =>
    simp only [List.cons_append, c12Lt, iha]
    by_cases ha : a < hi
    · simp only [ha, ↓reduceIte, List.append_assoc, cBtwn_append, cBtwn_eq_zero_of_ge hW, Nat.zero_add]
    · simp [ha]

theorem c12Btwn_skip_mid_ge {lo hi : ℕ} {A W B : List ℕ} (hW : ∀ w ∈ W, hi ≤ w) :
    c12Btwn lo hi (A ++ W ++ B) = c12Btwn lo hi (A ++ B) := by
  induction A with
  | nil =>
    simp only [List.nil_append]
    induction W with
    | nil => rfl
    | cons w ws ihw =>
      have hw : hi ≤ w := hW w List.mem_cons_self
      have hws : ∀ z ∈ ws, hi ≤ z := fun z hz => hW z (List.mem_cons_of_mem _ hz)
      simp [c12Btwn, ihw hws]; omega
  | cons a as iha =>
    simp only [List.cons_append, c12Btwn, iha]
    by_cases ha : lo < a ∧ a < hi
    · simp only [ha, and_self, ↓reduceIte, List.append_assoc, cBtwn_append,
        cBtwn_eq_zero_of_ge hW, Nat.zero_add]
    · simp [ha]

theorem c12Btwn_skip_mid_out {lo hi : ℕ} {A W B : List ℕ}
    (hW : ∀ w ∈ W, w ≤ lo ∨ hi ≤ w) :
    c12Btwn lo hi (A ++ W ++ B) = c12Btwn lo hi (A ++ B) := by
  have hcb : ∀ x, lo < x → cBtwn x hi W = 0 := by
    intro x hx
    induction W with
    | nil => rfl
    | cons w ws ihw =>
      have hw := hW w List.mem_cons_self
      have hws : ∀ z ∈ ws, z ≤ lo ∨ hi ≤ z := fun z hz => hW z (List.mem_cons_of_mem _ hz)
      simp [cBtwn, ihw hws]; omega
  induction A with
  | nil =>
    simp only [List.nil_append]
    induction W with
    | nil => rfl
    | cons w ws ihw =>
      have hw := hW w List.mem_cons_self
      have hws : ∀ z ∈ ws, z ≤ lo ∨ hi ≤ z := fun z hz => hW z (List.mem_cons_of_mem _ hz)
      simp [c12Btwn, ihw hws (fun x hx => by
        have := hcb x hx; simp [cBtwn] at this; omega)]; omega
  | cons a as iha =>
    simp only [List.cons_append, c12Btwn, iha]
    by_cases ha : lo < a ∧ a < hi
    · simp only [ha, and_self, ↓reduceIte, List.append_assoc, cBtwn_append, hcb a ha.1, Nat.zero_add]
    · simp [ha]

/-! ## Descending-append lemmas (`AllLt Q W`) -/

theorem c12_append_gt {W Q : List ℕ} (h : AllLt Q W) :
    c12 (W ++ Q) = c12 W + c12 Q := by
  induction W with
  | nil => simp [c12]
  | cons w ws ih =>
    have hw : ∀ q ∈ Q, q ≤ w := fun q hq => Nat.le_of_lt (h q hq w List.mem_cons_self)
    have hws : AllLt Q ws := fun q hq y hy => h q hq y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, c12, ih hws, cGt_append, cGt_eq_zero hw, Nat.add_zero]
    omega

theorem c12Lt_append_gt {W Q : List ℕ} (hi : ℕ) (h : AllLt Q W) :
    c12Lt hi (W ++ Q) = c12Lt hi W + c12Lt hi Q := by
  induction W with
  | nil => simp [c12Lt]
  | cons w ws ih =>
    have hw : ∀ q ∈ Q, q ≤ w := fun q hq => Nat.le_of_lt (h q hq w List.mem_cons_self)
    have hws : AllLt Q ws := fun q hq y hy => h q hq y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, c12Lt, ih hws, cBtwn_append, cBtwn_eq_zero_of_le hw, Nat.add_zero]
    split_ifs <;> omega

theorem c12Gt_append_gt {W Q : List ℕ} (lo : ℕ) (h : AllLt Q W) :
    c12Gt lo (W ++ Q) = c12Gt lo W + c12Gt lo Q := by
  induction W with
  | nil => simp [c12Gt]
  | cons w ws ih =>
    have hw : ∀ q ∈ Q, q ≤ w := fun q hq => Nat.le_of_lt (h q hq w List.mem_cons_self)
    have hws : AllLt Q ws := fun q hq y hy => h q hq y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, c12Gt, ih hws, cGt_append, cGt_eq_zero hw, Nat.add_zero]
    split_ifs <;> omega

theorem c12Btwn_append_gt {W Q : List ℕ} (lo hi : ℕ) (h : AllLt Q W) :
    c12Btwn lo hi (W ++ Q) = c12Btwn lo hi W + c12Btwn lo hi Q := by
  induction W with
  | nil => simp [c12Btwn]
  | cons w ws ih =>
    have hw : ∀ q ∈ Q, q ≤ w := fun q hq => Nat.le_of_lt (h q hq w List.mem_cons_self)
    have hws : AllLt Q ws := fun q hq y hy => h q hq y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, c12Btwn, ih hws, cBtwn_append, cBtwn_eq_zero_of_le hw, Nat.add_zero]
    split_ifs <;> omega

theorem c312_append_gt {W Q : List ℕ} (h : AllLt Q W) :
    c312 (W ++ Q) = c312 W + W.length * c12 Q + c312 Q := by
  induction W with
  | nil => simp [c312]
  | cons w ws ih =>
    have hw : ∀ q ∈ Q, q < w := fun q hq => h q hq w List.mem_cons_self
    have hws : AllLt Q ws := fun q hq y hy => h q hq y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, c312, ih hws, c12Lt_append_gt w hws, c12Lt_eq_c12 hw,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem c312Gt_append_gt_below {lo : ℕ} {W Q : List ℕ}
    (h : AllLt Q W) (hlo : ∀ w ∈ W, lo < w) :
    c312Gt lo (W ++ Q) = c312 W + W.length * c12Gt lo Q + c312Gt lo Q := by
  induction W with
  | nil => simp [c312Gt, c312]
  | cons w ws ih =>
    have hw : ∀ q ∈ Q, q < w := fun q hq => h q hq w List.mem_cons_self
    have hws : AllLt Q ws := fun q hq y hy => h q hq y (List.mem_cons_of_mem _ hy)
    have hlow : lo < w := hlo w List.mem_cons_self
    have hlows : ∀ y ∈ ws, lo < y := fun y hy => hlo y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, c312Gt, c312, ih hws hlows, hlow, ↓reduceIte,
      c12Btwn_append_gt lo w hws, c12Btwn_eq_c12Lt hlows, c12Btwn_eq_c12Gt hw,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem c1423_append_gt {W Q : List ℕ} (h : AllLt Q W) :
    c1423 (W ++ Q) = c1423 W + c1423 Q := by
  induction W with
  | nil => simp [c1423]
  | cons w ws ih =>
    have hw : ∀ q ∈ Q, q ≤ w := fun q hq => Nat.le_of_lt (h q hq w List.mem_cons_self)
    have hws : AllLt Q ws := fun q hq y hy => h q hq y (List.mem_cons_of_mem _ hy)
    have h312 : c312Gt w (ws ++ Q) = c312Gt w ws := by
      clear ih h
      induction ws with
      | nil => simp [c312Gt, c312Gt_eq_zero hw]
      | cons y ys ihy =>
        have hys : AllLt Q ys := fun q hq z hz => hws q hq z (List.mem_cons_of_mem _ hz)
        simp only [List.cons_append, c312Gt, ihy hys, c12Btwn_append_gt w y hys,
          c12Btwn_eq_zero_of_le hw, Nat.add_zero]
    simp only [List.cons_append, c1423, ih hws, h312]
    omega

/-! ## General sandwich theorems (`P ++ W ++ Q` with `P, Q < W`) -/

theorem c312_sandwich {P W Q : List ℕ} (hPW : AllLt P W) (hQW : AllLt Q W) :
    c312 (P ++ W ++ Q) = c312 W + W.length * c12 Q + c312 (P ++ Q) := by
  induction P with
  | nil =>
    simp only [List.nil_append]
    exact c312_append_gt hQW
  | cons p ps ih =>
    have hpW : ∀ w ∈ W, p ≤ w := fun w hw => Nat.le_of_lt (hPW p List.mem_cons_self w hw)
    have hpsW : AllLt ps W := fun x hx w hw => hPW x (List.mem_cons_of_mem _ hx) w hw
    simp only [List.cons_append, c312, ih hpsW, c12Lt_skip_mid hpW]
    omega

private theorem c312Gt_sandwich {lo : ℕ} {P W Q : List ℕ}
    (hloW : ∀ w ∈ W, lo < w) (hPW : AllLt P W) (hQW : AllLt Q W) :
    c312Gt lo (P ++ W ++ Q) = c312 W + W.length * c12Gt lo Q + c312Gt lo (P ++ Q) := by
  induction P with
  | nil =>
    simp only [List.nil_append]
    exact c312Gt_append_gt_below hQW hloW
  | cons p ps ih =>
    have hpW : ∀ w ∈ W, p ≤ w := fun w hw => Nat.le_of_lt (hPW p List.mem_cons_self w hw)
    have hpsW : AllLt ps W := fun x hx w hw => hPW x (List.mem_cons_of_mem _ hx) w hw
    simp only [List.cons_append, c312Gt, ih hpsW, c12Btwn_skip_mid_ge hpW]
    omega

theorem c1423_sandwich {P W Q : List ℕ} (hPW : AllLt P W) (hQW : AllLt Q W) :
    c1423 (P ++ W ++ Q) =
      c1423 W + P.length * c312 W + W.length * c12W P Q + c1423 (P ++ Q) := by
  induction P with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, c12W, Nat.mul_zero, Nat.add_zero]
    exact c1423_append_gt hQW
  | cons p ps ih =>
    have hpW : ∀ w ∈ W, p < w := fun w hw => hPW p List.mem_cons_self w hw
    have hpsW : AllLt ps W := fun x hx w hw => hPW x (List.mem_cons_of_mem _ hx) w hw
    simp only [List.cons_append, c1423, ih hpsW, c312Gt_sandwich hpW hpsW hQW,
      List.length_cons, c12W, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/-! ## General adjacent-swap lemmas when `[x, y]` brackets `L` and `R` -/

theorem c12_swap {L R : List ℕ} {x y : ℕ} (hxy : x < y) :
    c12 (L ++ [x, y] ++ R) = c12 (L ++ [y, x] ++ R) + 1 := by
  induction L with
  | nil =>
    simp only [List.nil_append, List.cons_append, c12, cGt, hxy, ↓reduceIte,
      Nat.not_lt.mpr (Nat.le_of_lt hxy)]
    omega
  | cons z zs ih =>
    have hp : (zs ++ [x, y] ++ R).Perm (zs ++ [y, x] ++ R) :=
      ((List.Perm.swap y x []).append_left zs).append_right R
    simp only [List.cons_append, c12, ih, cGt_perm hp z]
    omega

theorem c12Gt_swap {L R : List ℕ} {x y v : ℕ} (hxy : x < y) (hxv : x ≤ v) :
    c12Gt v (L ++ [x, y] ++ R) = c12Gt v (L ++ [y, x] ++ R) := by
  induction L with
  | nil =>
    simp only [List.nil_append, List.cons_append, c12Gt, cGt,
      Nat.not_lt.mpr hxv, Nat.not_lt.mpr (Nat.le_of_lt hxy), ↓reduceIte, Nat.add_zero]
  | cons z zs ih =>
    have hp : (zs ++ [x, y] ++ R).Perm (zs ++ [y, x] ++ R) :=
      ((List.Perm.swap y x []).append_left zs).append_right R
    simp only [List.cons_append, c12Gt, ih, cGt_perm hp z]

private theorem c12Lt_swap {L R : List ℕ} {x y z : ℕ} (hzy : z ≤ y) :
    c12Lt z (L ++ [x, y] ++ R) = c12Lt z (L ++ [y, x] ++ R) := by
  induction L with
  | nil =>
    simp only [List.nil_append, List.cons_append, c12Lt, cBtwn,
      Nat.not_lt.mpr hzy, ↓reduceIte, Nat.add_zero]
    by_cases hxz : x < z
    · simp [hxz]
    · simp [hxz]
  | cons w ws ih =>
    have hp : (ws ++ [x, y] ++ R).Perm (ws ++ [y, x] ++ R) :=
      ((List.Perm.swap y x []).append_left ws).append_right R
    simp only [List.cons_append, c12Lt, ih, cBtwn_perm hp w z]

theorem c312_swap {L R : List ℕ} {x y : ℕ} (hxy : x < y)
    (hL : ∀ z ∈ L, z ≤ y) (hR : ∀ z ∈ R, x ≤ z) :
    c312 (L ++ [y, x] ++ R) = c312 (L ++ [x, y] ++ R) + cBtwn x y R := by
  induction L with
  | nil =>
    have hRx : c12Lt x R = 0 := c12Lt_eq_zero hR
    have hyx : ¬ y < x := Nat.not_lt.mpr (Nat.le_of_lt hxy)
    simp only [List.nil_append, List.cons_append, c312, c12Lt, hRx, hxy, hyx, ↓reduceIte,
      Nat.add_zero]
    omega
  | cons z zs ih =>
    have hz : z ≤ y := hL z List.mem_cons_self
    have hzs : ∀ w ∈ zs, w ≤ y := fun w hw => hL w (List.mem_cons_of_mem _ hw)
    simp only [List.cons_append, c312, ih hzs, c12Lt_swap hz]
    omega

private theorem c12Btwn_swap_out {L R : List ℕ} {x y lo hi : ℕ}
    (hxlo : x ≤ lo) (hhiy : hi ≤ y) :
    c12Btwn lo hi (L ++ [x, y] ++ R) = c12Btwn lo hi (L ++ [y, x] ++ R) := by
  have h1 : ∀ w ∈ ([x, y] : List ℕ), w ≤ lo ∨ hi ≤ w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hxlo
    · exact Or.inr hhiy
  have h2 : ∀ w ∈ ([y, x] : List ℕ), w ≤ lo ∨ hi ≤ w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr hhiy
    · exact Or.inl hxlo
  rw [c12Btwn_skip_mid_out h1, c12Btwn_skip_mid_out h2]

private theorem c312Gt_swap {L R : List ℕ} {x y z : ℕ}
    (hxz : x ≤ z) (hL : ∀ w ∈ L, w ≤ y) :
    c312Gt z (L ++ [x, y] ++ R) = c312Gt z (L ++ [y, x] ++ R) := by
  induction L with
  | nil =>
    have hcb : ∀ hzy : z < y, c12Btwn z y (x :: R) = c12Btwn z y R := by
      intro _; simp [c12Btwn, Nat.not_lt.mpr hxz]
    simp only [List.nil_append, List.cons_append, c312Gt, Nat.not_lt.mpr hxz, ↓reduceIte,
      Nat.add_zero]
    by_cases hzy : z < y
    · simp [hzy, hcb hzy]
    · simp [hzy]
  | cons w ws ih =>
    have hw : w ≤ y := hL w List.mem_cons_self
    have hws : ∀ u ∈ ws, u ≤ y := fun u hu => hL u (List.mem_cons_of_mem _ hu)
    simp only [List.cons_append, c312Gt, ih hws, c12Btwn_swap_out hxz hw]

theorem c1423_swap {L R : List ℕ} {x y : ℕ} (hxy : x < y)
    (hL : ∀ z ∈ L, x ≤ z ∧ z ≤ y) (hR : ∀ z ∈ R, z ≤ y) :
    c1423 (L ++ [x, y] ++ R) = c1423 (L ++ [y, x] ++ R) + c12Btwn x y R := by
  induction L with
  | nil =>
    have hyR : c312Gt y R = 0 := c312Gt_eq_zero hR
    have hyx : ¬ y < x := Nat.not_lt.mpr (Nat.le_of_lt hxy)
    simp only [List.nil_append, List.cons_append, c1423, c312Gt, hyR, hxy, hyx, ↓reduceIte,
      Nat.add_zero]
    omega
  | cons z zs ih =>
    have hz := hL z List.mem_cons_self
    have hzs : ∀ w ∈ zs, x ≤ w ∧ w ≤ y := fun w hw => hL w (List.mem_cons_of_mem _ hw)
    simp only [List.cons_append, c1423, ih hzs,
      c312Gt_swap hz.1 (fun w hw => (hzs w hw).2)]
    omega

/-! ## Exact single-block formulas on `List.range' s b` -/

theorem two_dvd_mul_pred (b : ℕ) : 2 ∣ b * (b - 1) := by
  cases b with
  | zero => simp
  | succ k =>
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by simp; ring⟩
    · exact ⟨(m + 1) * (2 * m + 1), by simp; ring⟩

theorem six_dvd_mul_pred_pred (b : ℕ) : 6 ∣ b * (b - 1) * (b - 2) := by
  cases b with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ m =>
      let q := m / 6
      have hq : m = 6 * q + m % 6 := (Nat.div_add_mod m 6).symm
      have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hr with h | h | h | h | h | h
      · rw [hq, h]; exact ⟨q * (6 * q + 1) * (6 * q + 2), by simp; ring⟩
      · rw [hq, h]; exact ⟨(2 * q + 1) * (3 * q + 1) * (6 * q + 1), by simp; ring⟩
      · rw [hq, h]; exact ⟨(3 * q + 2) * (2 * q + 1) * (6 * q + 2), by simp; ring⟩
      · rw [hq, h]; exact ⟨(6 * q + 5) * (3 * q + 2) * (2 * q + 1), by simp; ring⟩
      · rw [hq, h]; exact ⟨(q + 1) * (6 * q + 5) * (6 * q + 4), by simp; ring⟩
      · rw [hq, h]; exact ⟨(6 * q + 7) * (q + 1) * (6 * q + 5), by simp; ring⟩

theorem cGt_range' (s b : ℕ) : cGt s (List.range' (s + 1) b) = b := by
  exact (cGt_eq_length (fun x hx => by have := List.mem_range'_1.mp hx; omega)).trans
    (List.length_range')

theorem c12_range' (s b : ℕ) : c12 (List.range' s b) = b * (b - 1) / 2 := by
  induction b generalizing s with
  | zero => simp [c12]
  | succ b ih =>
    rw [List.range'_succ, c12, ih (s + 1), cGt_range', show b + 1 - 1 = b by omega]
    obtain ⟨k2, hk2⟩ := two_dvd_mul_pred b
    obtain ⟨k2', hk2'⟩ := two_dvd_mul_pred (b + 1)
    rw [show b + 1 - 1 = b by omega] at hk2'
    have hstep : (b + 1) * b = b * (b - 1) + 2 * b := by
      cases b with
      | zero => simp
      | succ m => simp; ring
    rw [hk2, hk2'] at hstep ⊢
    omega

theorem c12_range'_reverse (s b : ℕ) : c12 (List.range' s b).reverse = 0 := by
  induction b generalizing s with
  | zero => simp [c12]
  | succ b ih =>
    rw [List.range'_concat, List.reverse_append, one_mul, List.reverse_singleton,
      List.singleton_append, c12, ih s]
    have h0 : cGt (s + b) (List.range' s b).reverse = 0 :=
      cGt_eq_zero (fun x hx => by have := List.mem_range'_1.mp (List.mem_reverse.mp hx); omega)
    omega

theorem c12_rdl_range' (s b : ℕ) :
    c12 ((List.range' s b).reverse ++ List.range' s b) = b * (b - 1) := by
  induction b generalizing s with
  | zero => simp [c12]
  | succ b ih =>
    rw [List.range'_concat, List.reverse_append, one_mul, List.reverse_singleton,
      List.singleton_append, List.cons_append, c12]
    have htop : cGt (s + b) ((List.range' s b).reverse ++ (List.range' s b ++ [s + b])) = 0 :=
      cGt_eq_zero (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · have := List.mem_range'_1.mp (List.mem_reverse.mp hx); omega
        · rcases List.mem_append.mp hx with hx | hx
          · have := List.mem_range'_1.mp hx; omega
          · simp only [List.mem_singleton] at hx; omega)
    rw [htop, Nat.add_zero]
    have happend : ∀ u : List ℕ, (∀ x ∈ u, x < s + b) →
        c12 (u ++ [s + b]) = c12 u + u.length := by
      intro u hu
      induction u with
      | nil => simp [c12, cGt]
      | cons z zs ihu =>
        have hz := hu z List.mem_cons_self
        have hzs : ∀ w ∈ zs, w < s + b := fun w hw => hu w (List.mem_cons_of_mem _ hw)
        simp [c12, ihu hzs, cGt_append, cGt, hz]
        omega
    rw [← List.append_assoc, happend _ (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · have := List.mem_range'_1.mp (List.mem_reverse.mp hx); omega
      · have := List.mem_range'_1.mp hx; omega), ih s, List.length_append,
      List.length_reverse, List.length_range']
    cases b with
    | zero => simp
    | succ k => simp [Nat.add_mul, Nat.mul_add]; omega

private theorem c12Gt_eq_c12 {lo : ℕ} {u : List ℕ} (h : ∀ x ∈ u, lo < x) :
    c12Gt lo u = c12 u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : lo < x := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, lo < y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12Gt, c12, hx, ih hxs]

private theorem c12W_cons_right_le {s : ℕ} {u q : List ℕ} (h : ∀ x ∈ u, s ≤ x) :
    c12W u (s :: q) = c12W u q := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : ¬ x < s := Nat.not_lt.mpr (h x List.mem_cons_self)
    have hxs : ∀ y ∈ xs, s ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [c12W, c12Gt, hx, ih hxs]

theorem c12W_range' (s b : ℕ) :
    c12W (List.range' s b).reverse (List.range' s b) = b * (b - 1) * (b - 2) / 6 := by
  rw [c12W_perm_left (List.reverse_perm _)]
  induction b generalizing s with
  | zero => simp [c12W]
  | succ b ih =>
    rw [List.range'_succ, c12W]
    have hgt : ∀ x ∈ List.range' (s + 1) b, s < x := fun x hx => by
      have := List.mem_range'_1.mp hx; omega
    have hfirst : c12Gt s (s :: List.range' (s + 1) b) = b * (b - 1) / 2 := by
      simp only [c12Gt, lt_irrefl, ↓reduceIte, Nat.add_zero]
      rw [c12Gt_eq_c12 hgt, c12_range']
    have hrest : c12W (List.range' (s + 1) b) (s :: List.range' (s + 1) b) =
        c12W (List.range' (s + 1) b) (List.range' (s + 1) b) :=
      c12W_cons_right_le (fun x hx => Nat.le_of_lt (hgt x hx))
    rw [hfirst, hrest, ih (s + 1), show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega]
    obtain ⟨k2, hk2⟩ := two_dvd_mul_pred b
    obtain ⟨k6, hk6⟩ := six_dvd_mul_pred_pred b
    obtain ⟨k6', hk6'⟩ := six_dvd_mul_pred_pred (b + 1)
    rw [show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega] at hk6'
    have hstep : (b + 1) * b * (b - 1) = b * (b - 1) * (b - 2) + 3 * (b * (b - 1)) := by
      cases b with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ k => simp; ring
    rw [hk6, hk6', hk2] at hstep ⊢
    omega

private theorem c312_append_max {u : List ℕ} {M : ℕ} (h : ∀ x ∈ u, x < M) :
    c312 (u ++ [M]) = c312 u := by
  induction u with
  | nil => simp [c312, c12Lt]
  | cons z zs ih =>
    have hz : z < M := h z List.mem_cons_self
    have hzs : ∀ w ∈ zs, w < M := fun w hw => h w (List.mem_cons_of_mem _ hw)
    have hskip : c12Lt z (zs ++ [M]) = c12Lt z zs := by
      simpa using (c12Lt_skip_mid (hi := z) (A := zs) (W := [M]) (B := [])
        (fun w hw => by simp only [List.mem_singleton] at hw; omega))
    simp [c312, ih hzs, hskip]

theorem c312_rdl_range' (s b : ℕ) :
    c312 ((List.range' s b).reverse ++ List.range' s b) = 2 * (b * (b - 1) * (b - 2) / 6) := by
  induction b generalizing s with
  | zero => simp [c312]
  | succ b ih =>
    rw [List.range'_concat, List.reverse_append, one_mul, List.reverse_singleton,
      List.singleton_append, List.cons_append, c312, ← List.append_assoc]
    have hlt : ∀ x ∈ (List.range' s b).reverse ++ List.range' s b, x < s + b := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := List.mem_range'_1.mp (List.mem_reverse.mp hx); omega
      · have := List.mem_range'_1.mp hx; omega
    have hskip : c12Lt (s + b) (((List.range' s b).reverse ++ List.range' s b) ++ [s + b]) =
        c12Lt (s + b) ((List.range' s b).reverse ++ List.range' s b) := by
      simpa using (c12Lt_skip_mid (hi := s + b)
        (A := (List.range' s b).reverse ++ List.range' s b) (W := [s + b]) (B := [])
        (fun w hw => by simp only [List.mem_singleton] at hw; omega))
    rw [c312_append_max hlt, ih s, hskip, c12Lt_eq_c12 hlt, c12_rdl_range',
      show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega]
    obtain ⟨k6, hk6⟩ := six_dvd_mul_pred_pred b
    obtain ⟨k6', hk6'⟩ := six_dvd_mul_pred_pred (b + 1)
    rw [show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega] at hk6'
    have hstep : (b + 1) * b * (b - 1) = b * (b - 1) * (b - 2) + 3 * (b * (b - 1)) := by
      cases b with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ k => simp; ring
    rw [hk6, hk6'] at hstep ⊢
    omega

private theorem c1423_append_max {u : List ℕ} {M : ℕ} (h : ∀ x ∈ u, x < M) :
    c1423 (u ++ [M]) = c1423 u := by
  induction u with
  | nil => simp [c1423, c312Gt]
  | cons z zs ih =>
    have hzs : ∀ w ∈ zs, w < M := fun w hw => h w (List.mem_cons_of_mem _ hw)
    have h312 : c312Gt z (zs ++ [M]) = c312Gt z zs := by
      clear ih h
      induction zs with
      | nil => simp [c312Gt, c12Btwn]
      | cons y ys ihy =>
        have hy : y < M := hzs y List.mem_cons_self
        have hys : ∀ w ∈ ys, w < M := fun w hw => hzs w (List.mem_cons_of_mem _ hw)
        have hskip : c12Btwn z y (ys ++ [M]) = c12Btwn z y ys := by
          simpa using (c12Btwn_skip_mid_ge (lo := z) (hi := y) (A := ys) (W := [M]) (B := [])
            (fun w hw => by simp only [List.mem_singleton] at hw; omega))
        simp [c312Gt, ihy hys, hskip]
    simp [c1423, ih hzs, h312]

theorem c1423_rdl_range' (s b : ℕ) :
    c1423 ((List.range' s b).reverse ++ List.range' s b) = 0 := by
  induction b generalizing s with
  | zero => simp [c1423]
  | succ b ih =>
    rw [List.range'_concat, List.reverse_append, one_mul, List.reverse_singleton,
      List.singleton_append, List.cons_append, c1423, ← List.append_assoc]
    have hlt : ∀ x ∈ (List.range' s b).reverse ++ List.range' s b, x < s + b := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := List.mem_range'_1.mp (List.mem_reverse.mp hx); omega
      · have := List.mem_range'_1.mp hx; omega
    have hzero : c312Gt (s + b) (((List.range' s b).reverse ++ List.range' s b) ++ [s + b]) = 0 :=
      c312Gt_eq_zero (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact Nat.le_of_lt (hlt x hx)
        · simp only [List.mem_singleton] at hx; omega)
    rw [c1423_append_max hlt, ih s, hzero]

end KrullPudwell
