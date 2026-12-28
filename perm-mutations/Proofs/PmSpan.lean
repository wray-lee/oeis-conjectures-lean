import Proofs.PmComm
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Basic

/-!
A spanning set with `n (n - 1) + 1` elements for the multilinear part of degree `n`.
-/

set_option linter.style.longLine false

namespace PermMut

variable {ι A : Type*} [NonUnitalNonAssocRing A]

/-- The three kinds of commutators. -/
inductive Ty | ll | lr | rr

/-- The commutator of a given kind. -/
def Ty.C : Ty → A → A → A → A
  | .ll => LL
  | .lr => LR
  | .rr => RR

theorem Ty.good (h : Six A) : ∀ t : Ty, Good (t.C : A → A → A → A)
  | .ll => h.goodLL
  | .lr => h.goodLR
  | .rr => h.goodRR

theorem Ty.inG (h : Six A) : ∀ (t : Ty) (a b c : A), InG (t.C a b c)
  | .ll => InG.LL h
  | .lr => InG.LR h
  | .rr => InG.RR h

/-- Left (`true`) or right (`false`) multiplication by `u`. -/
def op (o : Bool) (u y : A) : A := bif o then u * y else y * u

@[simp] theorem op_true (u y : A) : op true u y = u * y := rfl
@[simp] theorem op_false (u y : A) : op false u y = y * u := rfl
@[simp] theorem op_zero (o : Bool) (u : A) : op o u 0 = 0 := by cases o <;> simp
theorem op_add (o : Bool) (u y z : A) : op o u (y + z) = op o u y + op o u z := by
  cases o <;> simp [mul_add, add_mul]
theorem op_neg (o : Bool) (u y : A) : op o u (-y) = -op o u y := by cases o <;> simp
theorem op_sub (o : Bool) (u y z : A) : op o u (y - z) = op o u y - op o u z := by
  cases o <;> simp [mul_sub, sub_mul]

theorem InG.zero : InG (0 : A) := by constructor <;> simp [PermMut.LL, PermMut.LR, PermMut.RR]

theorem InG.add {k k' : A} (h : InG k) (h' : InG k') : InG (k + k') where
  ll x y := by
    have a := h.ll x y; have b := h'.ll x y
    simp only [PermMut.LL, mul_add, add_mul] at *
    linear_combination (norm := abel) a + b
  lr x y := by
    have a := h.lr x y; have b := h'.lr x y
    simp only [PermMut.LR, mul_add, add_mul] at *
    linear_combination (norm := abel) a + b
  rr x y := by
    have a := h.rr x y; have b := h'.rr x y
    simp only [PermMut.RR, mul_add, add_mul] at *
    linear_combination (norm := abel) a + b
  sw x y := by simp only [mul_add, add_mul, h.sw x y, h'.sw x y]
  pL c d := by simp only [mul_add, add_mul, h.pL c d, h'.pL c d]; abel
  pR c d := by simp only [mul_add, add_mul, h.pR c d, h'.pR c d]; abel

theorem InG.op (h : Six A) {k : A} (hk : InG k) (o : Bool) (u : A) : InG (PermMut.op o u k) := by
  cases o
  · exact hk.mulR h u
  · exact hk.mulL h u

theorem InG.op_labels {k : A} (hk : InG k) (o o' : Bool) (u v : A) :
    PermMut.op o u (PermMut.op o' v k) = PermMut.op o v (PermMut.op o' u k) := by
  cases o <;> cases o' <;> simp only [op_true, op_false]
  · exact hk.c3 u v
  · rw [← hk.c2, ← hk.c2, hk.sw]
  · exact hk.sw u v
  · exact hk.c1 u v

theorem InG.op_ops {k : A} (hk : InG k) (o o' : Bool) (u v : A) :
    PermMut.op o u (PermMut.op o' v k) = PermMut.op o' u (PermMut.op o v k) := by
  cases o <;> cases o' <;> simp only [op_true, op_false]
  · rw [← hk.c2, hk.sw]
  · rw [hk.sw, hk.c2]

/-- Operator word: `os` are the kinds, the list holds the labels and, at its end, the last slot. -/
def V (x : ι → A) (t : Ty) (a b : ι) : List Bool → List ι → A
  | [], [c] => t.C (x a) (x b) (x c)
  | o :: os, i :: l => op o (x i) (V x t a b os l)
  | _, _ => 0

section V
variable (x : ι → A) (t : Ty) (a b : ι)

@[simp] theorem V_nil_nil : V x t a b [] [] = 0 := rfl
@[simp] theorem V_nil_one (c : ι) : V x t a b [] [c] = t.C (x a) (x b) (x c) := rfl
@[simp] theorem V_nil_two (c d : ι) (l : List ι) : V x t a b [] (c :: d :: l) = 0 := rfl
@[simp] theorem V_cons_nil (o : Bool) (os : List Bool) : V x t a b (o :: os) [] = 0 := rfl
@[simp] theorem V_cons_cons (o : Bool) (os : List Bool) (i : ι) (l : List ι) :
    V x t a b (o :: os) (i :: l) = op o (x i) (V x t a b os l) := rfl

theorem V_len : ∀ (os : List Bool) (l : List ι), l.length ≠ os.length + 1 → V x t a b os l = 0
  | [], [], _ => rfl
  | [], [_], h => absurd rfl h
  | [], _ :: _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | o :: os, i :: l, h => by
    rw [V_cons_cons, V_len os l (by simpa using h), op_zero]

variable {x t a b}

theorem V_inG (h : Six A) : ∀ (os : List Bool) (l : List ι), InG (V x t a b os l)
  | [], [] => InG.zero
  | [], [_] => t.inG h _ _ _
  | [], _ :: _ :: _ => InG.zero
  | _ :: _, [] => InG.zero
  | o :: os, i :: l => (V_inG h os l).op h o (x i)

theorem V_perm (h : Six A) {l l' : List ι} (hl : l.Perm l') :
    ∀ os, V x t a b os l = V x t a b os l' := by
  induction hl with
  | nil => intro; rfl
  | @cons i l l' hl ih =>
    intro os
    cases os with
    | nil =>
      by_cases hn : l = []
      · subst hn; rw [List.nil_perm.mp hl]
      · have hn' : l' ≠ [] := fun e => hn (by subst e; exact List.perm_nil.mp hl)
        obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil hn
        obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil hn'
        rfl
    | cons o os => rw [V_cons_cons, V_cons_cons, ih]
  | swap i j l =>
    intro os
    match os, l with
    | [], _ => rfl
    | [o], [] =>
      cases o
      · exact (t.good h).swapR _ _ _ _
      · exact (t.good h).swapL _ _ _ _
    | [o], _ :: _ => simp
    | o :: o' :: os, l =>
      simp only [V_cons_cons]
      exact (V_inG h os l).op_labels o o' _ _
  | trans _ _ ih ih' => intro os; rw [ih, ih']

theorem V_perm_ops (h : Six A) {os os' : List Bool} (ho : os.Perm os') :
    ∀ l, V x t a b os l = V x t a b os' l := by
  induction ho with
  | nil => intro; rfl
  | cons o _ ih =>
    intro l
    cases l with
    | nil => rfl
    | cons i l => rw [V_cons_cons, V_cons_cons, ih]
  | swap o o' os =>
    intro l
    match l with
    | [] => rfl
    | [_] => simp
    | i :: j :: l =>
      simp only [V_cons_cons]
      exact (V_inG h os l).op_ops o' o _ _
  | trans _ _ ih ih' => intro l; rw [ih, ih']

theorem V_anti (h : Six A) (t : Ty) (a b : ι) :
    ∀ (os : List Bool) (l : List ι), V x t a b os l = -V x t b a os l
  | [], [] => by simp
  | [], [_] => (t.good h).anti _ _ _
  | [], _ :: _ :: _ => by simp
  | _ :: _, [] => by simp
  | o :: os, i :: l => by rw [V_cons_cons, V_cons_cons, V_anti h t a b os l, op_neg]

theorem V_cyc (h : Six A) (t : Ty) (a b c : ι) : ∀ (os : List Bool) (l : List ι),
    V x t a b os (l ++ [c]) + V x t b c os (l ++ [a]) + V x t c a os (l ++ [b]) = 0
  | [], [] => (t.good h).cyc _ _ _
  | [], [_] => by simp
  | [], _ :: _ :: _ => by simp
  | [_], [] => by simp
  | _ :: _ :: _, [] => by simp
  | o :: os, i :: l => by
    simp only [List.cons_append, V_cons_cons, ← op_add, V_cyc h t a b c os l, op_zero]

theorem V_conv1 (h : Six A) (a b : ι) : ∀ (os : List Bool) (l : List ι),
    V x .lr a b (os ++ [false]) l = V x .ll a b (os ++ [true]) l
  | [], [] => rfl
  | [], [_] => by simp
  | [], [_, _] => sub_eq_zero.mp (h.conv1 _ _ _ _)
  | [], _ :: _ :: _ :: _ => by simp
  | _ :: _, [] => rfl
  | o :: os, i :: l => by simp only [List.cons_append, V_cons_cons, V_conv1 h a b os l]

theorem V_conv2 (h : Six A) (a b : ι) : ∀ (os : List Bool) (l : List ι),
    V x .rr a b (os ++ [false]) l = V x .lr a b (os ++ [true]) l
  | [], [] => rfl
  | [], [_] => by simp
  | [], [_, _] => sub_eq_zero.mp (h.conv2 _ _ _ _)
  | [], _ :: _ :: _ :: _ => by simp
  | _ :: _, [] => rfl
  | o :: os, i :: l => by simp only [List.cons_append, V_cons_cons, V_conv2 h a b os l]

end V

section S
variable (K : Type*) [Field K] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
variable (x : ι → A)

/-- Span of the operator words of multidegree `M`. -/
def S (M : Multiset ι) : Submodule K A :=
  Submodule.span K {y | ∃ (t : Ty) (a b : ι) (os : List Bool) (l : List ι),
    a ::ₘ b ::ₘ (l : Multiset ι) = M ∧ y = V x t a b os l}

/-- Values of nonassociative words of multidegree `M`. -/
inductive Wd : Multiset ι → A → Prop
  | of (i : ι) : Wd {i} (x i)
  | mul {M N : Multiset ι} {u v : A} : Wd M u → Wd N v → Wd (M + N) (u * v)

variable {K x}

theorem InG.smul {k : A} (h : InG k) (r : K) : InG (r • k) where
  ll u v := by
    have := congrArg (r • ·) (h.ll u v)
    simpa only [PermMut.LL, mul_smul_comm, smul_mul_assoc, smul_sub, smul_zero] using this
  lr u v := by
    have := congrArg (r • ·) (h.lr u v)
    simpa only [PermMut.LR, mul_smul_comm, smul_mul_assoc, smul_sub, smul_zero] using this
  rr u v := by
    have := congrArg (r • ·) (h.rr u v)
    simpa only [PermMut.RR, mul_smul_comm, smul_mul_assoc, smul_sub, smul_zero] using this
  sw u v := by simp only [mul_smul_comm, smul_mul_assoc, h.sw u v]
  pL c d := by simp only [mul_smul_comm, smul_mul_assoc, h.pL c d, smul_add]
  pR c d := by simp only [mul_smul_comm, smul_mul_assoc, h.pR c d, smul_add]

theorem S_inG (h : Six A) {M : Multiset ι} {y : A} (hy : y ∈ S K x M) : InG y := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨t, a, b, os, l, -, rfl⟩ := hy; exact V_inG h os l
  | zero => exact InG.zero
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | smul r _ _ h1 => exact h1.smul r

theorem S_leaf {M : Multiset ι} {y : A} (hy : y ∈ S K x M) (o : Bool) (i : ι) :
    op o (x i) y ∈ S K x (i ::ₘ M) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, a, b, os, l, hM, rfl⟩ := hy
    refine Submodule.subset_span ⟨t, a, b, o :: os, i :: l, ?_, rfl⟩
    rw [← hM, ← Multiset.cons_coe, Multiset.cons_swap b i, Multiset.cons_swap a i]
  | zero => rw [op_zero]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [op_add]; exact add_mem h1 h2
  | smul r y _ h1 =>
    have : op o (x i) (r • y) = r • op o (x i) y := by
      cases o <;> simp only [op_true, op_false, mul_smul_comm, smul_mul_assoc]
    rw [this]; exact Submodule.smul_mem _ r h1

theorem S_word (h : Six A) {N : Multiset ι} {w : A} (hw : Wd x N w) :
    ∀ {M : Multiset ι} {y : A}, y ∈ S K x M → ∀ o, op o w y ∈ S K x (N + M) := by
  induction hw with
  | of i => intro M y hy o; rw [Multiset.singleton_add]; exact S_leaf hy o i
  | @mul N N' c d _ _ ihc ihd =>
    intro M y hy o
    have e : N + N' + M = N' + (N + M) := by rw [add_comm N N', add_assoc]
    have hG := S_inG h hy
    have h1 := ihd (ihc hy o) true
    have h2 := ihd (ihc hy o) false
    rw [e]
    cases o
    · have := add_mem h1 h2
      rwa [op_true, op_false, op_false, ← hG.pR] at this
    · have := add_mem h1 h2
      rwa [op_true, op_false, op_true, ← hG.pL] at this

theorem C_mem (h : Six A) (t : Ty) {M N P : Multiset ι} {u v w : A} (hu : Wd x M u)
    (hv : Wd x N v) (hw : Wd x P w) : t.C u v w ∈ S K x (M + N + P) := by
  have g := t.good (A := A) h
  have s1 : ∀ a b, ∀ {P w}, Wd x P w → t.C (x a) (x b) w ∈ S K x ({a} + {b} + P) := by
    intro a b P w hw
    induction hw with
    | of c => exact Submodule.subset_span ⟨t, a, b, [], [c], by simp [Multiset.singleton_add], rfl⟩
    | @mul P P' c d _ hd ihc _ =>
      rw [g.slot3, show ({a} + {b} + (P + P') : Multiset ι) = P' + ({a} + {b} + P) by abel]
      exact add_mem (S_word h hd ihc true) (S_word h hd ihc false)
  have s2 : ∀ b, ∀ {M u}, Wd x M u → ∀ {P w}, Wd x P w →
      t.C u (x b) w ∈ S K x (M + {b} + P) := by
    intro b M u hu P w hw
    induction hu with
    | of a => exact s1 a b hw
    | @mul M M' a d ha hd iha ihd =>
      rw [g.slot1]
      refine add_mem ?_ ?_
      · rw [show M + M' + {b} + P = M + (M' + {b} + P) by abel]
        exact S_word h ha ihd true
      · rw [show M + M' + {b} + P = M' + (M + {b} + P) by abel]
        exact S_word h hd iha false
  induction hv with
  | of b => exact s2 b hu hw
  | @mul N N' a d ha hd iha ihd =>
    rw [g.anti, g.slot1, g.anti d u, g.anti a u, mul_neg, neg_mul, ← neg_add, neg_neg]
    refine add_mem ?_ ?_
    · rw [show M + (N + N') + P = N + (M + N' + P) by abel]
      exact S_word h ha ihd true
    · rw [show M + (N + N') + P = N' + (M + N + P) by abel]
      exact S_word h hd iha false

variable (x) in
/-- Right-normed product of a list of generators. -/
def rn : List ι → A
  | [] => 0
  | [i] => x i
  | i :: j :: l => x i * rn (j :: l)

theorem rn_cons (i : ι) {l : List ι} (hl : l ≠ []) : rn x (i :: l) = x i * rn x l := by
  obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil hl; rfl

theorem Wd_rn : ∀ {l : List ι}, l ≠ [] → Wd x l (rn x l)
  | [], h => absurd rfl h
  | [i], _ => .of i
  | i :: j :: l, _ => by
    have := Wd.mul (.of (x := x) i) (Wd_rn (l := j :: l) (by simp))
    rwa [Multiset.singleton_add, Multiset.cons_coe] at this

theorem Wd_mod (h : Six A) {M : Multiset ι} {u : A} (hu : Wd x M u) :
    ∃ l : List ι, (l : Multiset ι) = M ∧ l ≠ [] ∧ u - rn x l ∈ S K x M ∧
      ∀ l' : List ι, l' ≠ [] → u * rn x l' - rn x (l ++ l') ∈ S K x (M + l') := by
  induction hu with
  | of i =>
    refine ⟨[i], rfl, by simp, by simp [rn], fun l' hl' => ?_⟩
    rw [List.singleton_append, rn_cons i hl', sub_self]; exact zero_mem _
  | @mul M N u v hu hv ihu ihv =>
    obtain ⟨l, rfl, hl, _, hA⟩ := ihu
    obtain ⟨m, rfl, hm, hB', hA'⟩ := ihv
    refine ⟨l ++ m, by simp, by simp [hl], ?_, fun l' hl' => ?_⟩
    · have h1 := S_word h hu hB' true
      have h2 := hA m hm
      have := add_mem h1 h2
      rwa [op_true, mul_sub, sub_add_sub_cancel] at this
    · have h1 := S_word h hu (hA' l' hl') true
      have h2 := hA (m ++ l') (by simp [hm])
      have h3 := C_mem (K := K) h .lr hu (Wd_rn (x := x) hl') hv
      have e : (l : Multiset ι) + m + l' = l + l' + m := by abel
      rw [← add_assoc] at h1
      rw [← Multiset.coe_add, ← add_assoc] at h2
      rw [← e] at h3
      have := sub_mem (add_mem h1 h2) h3
      rw [List.append_assoc]
      convert this using 1
      simp only [op_true, Ty.C, LR, mul_sub]; abel

theorem rn_perm_tail (h : Six A) {l l' : List ι} (hl : l.Perm l') :
    ∀ i, rn x (i :: l) - rn x (i :: l') ∈ S K x (i :: l : List ι) := by
  induction hl with
  | nil => intro i; rw [sub_self]; exact zero_mem _
  | @cons j l l' _ ih =>
    intro i
    have := S_leaf (ih j) true i
    rwa [op_true, mul_sub] at this
  | swap j k l =>
    intro i
    cases l with
    | nil =>
      have a1 := C_mem (K := K) h .lr (.of (x := x) i) (.of j) (.of k)
      have a2 := C_mem (K := K) h .lr (.of (x := x) i) (.of k) (.of j)
      have a3 := C_mem (K := K) h .rr (.of (x := x) i) (.of k) (.of j)
      have a4 := C_mem (K := K) h .rr (.of (x := x) i) (.of j) (.of k)
      have e : (([i, k, j] : List ι) : Multiset ι) = {i} + {j} + {k} := by
        rw [add_right_comm]; rfl
      have e' : ({i} + {k} + {j} : Multiset ι) = {i} + {j} + {k} := by abel
      rw [e'] at a2 a3
      rw [e]
      have := add_mem (sub_mem a1 a2) (sub_mem a3 a4)
      convert this using 1
      have f := h.f3 (x i) (x k) (x j)
      simp only [rn, Ty.C, LR, RR]
      linear_combination (norm := abel) f
    | cons m s =>
      have := S_leaf (C_mem (K := K) h .ll (.of (x := x) k) (.of j)
        (Wd_rn (x := x) (l := m :: s) (by simp))) true i
      rw [op_true] at this
      have e : ((i :: k :: j :: m :: s : List ι) : Multiset ι) =
          i ::ₘ ({k} + {j} + ((m :: s : List ι) : Multiset ι)) := by
        rw [add_assoc, Multiset.singleton_add, Multiset.singleton_add]; rfl
      rw [e]
      convert this using 1
      simp [rn, Ty.C, LL, mul_sub]
  | @trans l₁ l₂ l₃ h1 _ ih ih' =>
    intro i
    have e : ((i :: l₂ : List ι) : Multiset ι) = (i :: l₁ : List ι) :=
      Multiset.coe_eq_coe.mpr (h1.symm.cons i)
    have := add_mem (ih i) (e ▸ ih' i)
    rwa [sub_add_sub_cancel] at this

theorem rn_perm [DecidableEq ι] (h : Six A) {l l' : List ι} (hl : l.Perm l') (h3 : 3 ≤ l.length) :
    rn x l - rn x l' ∈ S K x l := by
  match l, l', hl with
  | [], _, _ => simp at h3
  | _ :: _, [], hl => simp at hl
  | i :: t, j :: t', hl =>
    by_cases hij : i = j
    · subst hij; exact rn_perm_tail h (List.Perm.cons_inv hl) i
    · have hj : j ∈ t := by
        have := hl.symm.subset (List.mem_cons_self (a := j))
        simpa [Ne.symm hij] using this
      have p1 : t.Perm (j :: t.erase j) := List.perm_cons_erase hj
      have p2 : t'.Perm (i :: t.erase j) := List.Perm.cons_inv
        ((hl.symm.trans (p1.cons i)).trans (List.Perm.swap j i _))
      have hs : t.erase j ≠ [] := by
        intro e
        have := p1.length_eq
        rw [e] at this
        simp at h3 this
        omega
      generalize t.erase j = s at p1 p2 hs
      have e1 := rn_perm_tail (K := K) (x := x) h p1 i
      have e2 := rn_perm_tail (K := K) (x := x) h p2 j
      have e3 := C_mem (K := K) h .ll (.of (x := x) i) (.of j) (Wd_rn (x := x) hs)
      have q2 : ((j :: t' : List ι) : Multiset ι) = (i :: t : List ι) :=
        Multiset.coe_eq_coe.mpr hl.symm
      have q3 : ({i} + {j} + (s : Multiset ι)) = (i :: t : List ι) := by
        rw [add_assoc, Multiset.singleton_add, Multiset.singleton_add]
        exact Multiset.coe_eq_coe.mpr (p1.symm.cons i)
      rw [q2] at e2
      rw [q3] at e3
      have := sub_mem (add_mem e1 e3) e2
      convert this using 1
      rw [rn_cons i (l := j :: s) (by simp), rn_cons j hs, rn_cons j (l := i :: s) (by simp),
        rn_cons i hs]
      simp only [Ty.C, LL]; abel

/-- Two words of the same multidegree of size at least three agree modulo operator words. -/
theorem Wd_sub [DecidableEq ι] (h : Six A) {l : List ι} (h3 : 3 ≤ l.length) {u : A}
    (hu : Wd x (l : Multiset ι) u) : u - rn x l ∈ S K x l := by
  obtain ⟨m, hm, _, h1, _⟩ := Wd_mod (K := K) h hu
  have p : l.Perm m := (Multiset.coe_eq_coe.mp hm).symm
  have := sub_mem h1 (rn_perm (K := K) (x := x) h p h3)
  rwa [sub_sub_sub_cancel_right] at this

end S

section Count
variable {K : Type*} [Field K] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
variable {m : ℕ} (x : Fin (m + 3) → A)

/-- The remaining labels. -/
def rest (b : Fin (m + 2)) : List (Fin (m + 3)) := ((List.finRange (m + 3)).erase 0).erase b.succ

theorem rest_perm (b : Fin (m + 2)) :
    ((0 : Fin (m + 3)) :: b.succ :: rest b).Perm (List.finRange (m + 3)) := by
  have h0 : (0 : Fin (m + 3)) ∈ List.finRange (m + 3) := List.mem_finRange _
  have h1 : b.succ ∈ (List.finRange (m + 3)).erase 0 :=
    (List.mem_erase_of_ne (Fin.succ_ne_zero b)).mpr (List.mem_finRange _)
  exact ((List.perm_cons_erase h1).symm.cons 0).trans (List.perm_cons_erase h0).symm

/-- The kinds of canonical operator words. -/
def kind : Fin (m + 1) ⊕ Bool → Ty × List Bool
  | .inl r => (.ll, List.replicate r true ++ List.replicate (m - r) false)
  | .inr true => (.lr, List.replicate m true)
  | .inr false => (.rr, List.replicate m true)

/-- The canonical operator words. -/
def E (p : (Fin (m + 1) ⊕ Bool) × Fin (m + 2)) : A :=
  V x (kind p.1).1 0 p.2.succ (kind p.1).2 (rest p.2)

theorem ops_perm (os : List Bool) :
    os.Perm (List.replicate (os.count true) true ++ List.replicate (os.count false) false) := by
  rw [List.perm_iff_count]
  intro b
  cases b <;> simp [List.count_replicate]

theorem ops_false {os : List Bool} (h : false ∈ os) : os.Perm (os.erase false ++ [false]) :=
  (List.perm_cons_erase h).trans (List.perm_append_singleton _ _).symm

theorem ops_true {os : List Bool} (h : false ∉ os) : os = List.replicate os.length true := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩
  cases b
  · exact absurd hb h
  · rfl

theorem V_mem_span (h : Six A) (b : Fin (m + 2)) {l : List (Fin (m + 3))}
    (hl : ((0 : Fin (m + 3)) :: b.succ :: l).Perm (List.finRange (m + 3))) (t : Ty)
    (os : List Bool) : V x t 0 b.succ os l ∈ Submodule.span K (Set.range (E x)) := by
  have hr : l.Perm (rest b) :=
    List.Perm.cons_inv (List.Perm.cons_inv (hl.trans (rest_perm b).symm))
  have hlen : l.length = m + 1 := by simpa using hl.length_eq
  rw [V_perm h hr]
  have hlen' : (rest b).length = m + 1 := hr.length_eq ▸ hlen
  have ll : ∀ os : List Bool, V x .ll 0 b.succ os (rest b) ∈ Submodule.span K (Set.range (E x)) := by
    intro os
    by_cases ho : os.length = m
    · have hc : os.count true + os.count false = m := by
        rw [← ho, ← (ops_perm os).length_eq.symm]; simp
      refine Submodule.subset_span ⟨(.inl ⟨os.count true, by omega⟩, b), ?_⟩
      rw [V_perm_ops h (ops_perm os)]
      simp only [E, kind]
      rw [show m - os.count true = os.count false by omega]
    · rw [V_len _ _ _ _ _ _ (by omega)]; exact zero_mem _
  have lr : ∀ os : List Bool, V x .lr 0 b.succ os (rest b) ∈ Submodule.span K (Set.range (E x)) := by
    intro os
    by_cases ho : os.length = m
    · by_cases hf : false ∈ os
      · rw [V_perm_ops h (ops_false hf), V_conv1 h]; exact ll _
      · refine Submodule.subset_span ⟨(.inr true, b), ?_⟩
        rw [ops_true hf, ho]; rfl
    · rw [V_len _ _ _ _ _ _ (by omega)]; exact zero_mem _
  cases t with
  | ll => exact ll os
  | lr => exact lr os
  | rr =>
    by_cases ho : os.length = m
    · by_cases hf : false ∈ os
      · rw [V_perm_ops h (ops_false hf), V_conv2 h]; exact lr _
      · refine Submodule.subset_span ⟨(.inr false, b), ?_⟩
        rw [ops_true hf, ho]; rfl
    · rw [V_len _ _ _ _ _ _ (by omega)]; exact zero_mem _

theorem S_le_span (h : Six A) :
    S K x (List.finRange (m + 3) : List (Fin (m + 3))) ≤ Submodule.span K (Set.range (E x)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t, a, b, os, l, hM, rfl⟩
  have hp : (a :: b :: l).Perm (List.finRange (m + 3)) := Multiset.coe_eq_coe.mp hM
  have key : ∀ (b : Fin (m + 3)) (l : List (Fin (m + 3))),
      (0 :: b :: l).Perm (List.finRange (m + 3)) →
      V x t 0 b os l ∈ Submodule.span K (Set.range (E x)) := by
    intro b l hl
    have hb : b ≠ 0 := by
      have := hl.nodup_iff.mpr (List.nodup_finRange _)
      rintro rfl; simp at this
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hb
    exact V_mem_span x h b hl t os
  by_cases ha : a = 0
  · subst ha; exact key b l hp
  by_cases hb : b = 0
  · subst hb
    rw [SetLike.mem_coe, V_anti h]
    exact neg_mem (key a l ((List.Perm.swap a 0 l).trans hp))
  · have h0 : (0 : Fin (m + 3)) ∈ l := by
      have := hp.symm.subset (List.mem_finRange (0 : Fin (m + 3)))
      simpa [Ne.symm ha, Ne.symm hb] using this
    have pl : l.Perm (l.erase 0 ++ [0]) :=
      (List.perm_cons_erase h0).trans (List.perm_append_singleton _ _).symm
    generalize l.erase 0 = s at pl
    have hc := V_cyc (x := x) h t a b 0 os s
    rw [V_anti h t b 0] at hc
    have e : V x t a b os l = V x t 0 b os (s ++ [a]) - V x t 0 a os (s ++ [b]) := by
      rw [V_perm h pl]
      linear_combination (norm := abel) hc
    have cnt := List.perm_iff_count.mp ((((pl.cons b).cons a).symm).trans hp)
    rw [SetLike.mem_coe, e]
    refine sub_mem (key b _ ?_) (key a _ ?_)
    · refine List.perm_iff_count.mpr fun z => ?_
      rw [← cnt z]
      simp only [List.count_cons, List.count_append, List.count_nil]; omega
    · refine List.perm_iff_count.mpr fun z => ?_
      rw [← cnt z]
      simp only [List.count_cons, List.count_append, List.count_nil]; omega

/-- All multilinear words of degree `m + 3` lie in the span of `(m + 3) (m + 2) + 1` elements. -/
theorem Wd_mem_span (h : Six A) {u : A}
    (hu : Wd x (List.finRange (m + 3) : List (Fin (m + 3))) u) :
    u ∈ Submodule.span K (Set.range fun o : Option ((Fin (m + 1) ⊕ Bool) × Fin (m + 2)) =>
      o.elim (rn x (List.finRange (m + 3))) (E x)) := by
  have h1 := S_le_span (K := K) x h (Wd_sub (K := K) h (by simp) hu)
  have h2 : Submodule.span K (Set.range (E x)) ≤ Submodule.span K (Set.range
      fun o : Option ((Fin (m + 1) ⊕ Bool) × Fin (m + 2)) =>
        o.elim (rn x (List.finRange (m + 3))) (E x)) :=
    Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨some p, rfl⟩)
  have h3 := add_mem (h2 h1) (Submodule.subset_span (R := K)
    (s := Set.range fun o : Option ((Fin (m + 1) ⊕ Bool) × Fin (m + 2)) =>
      o.elim (rn x (List.finRange (m + 3))) (E x)) ⟨none, rfl⟩)
  simpa using h3

theorem card_index : Fintype.card (Option ((Fin (m + 1) ⊕ Bool) × Fin (m + 2))) =
    (m + 3) + (m + 3 - 1) ^ 2 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, Nat.add_sub_cancel]
  rw [show m + 3 - 1 = m + 2 by omega]; ring

end Count

end PermMut
