import Proofs.KrullPudwell_Defs

namespace KrullPudwell

private def lastN (b c : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => lastN b c ds + if c < d ∧ d < b then 1 else 0

private def thirdN (a b : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => thirdN a b cs + if a < c ∧ c+1 < b then lastN b c cs else 0

private def secondN (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => secondN a bs + if a+2 < b then thirdN a b bs else 0

def occFast : List Nat → Nat
  | [] => 0
  | a :: as => occFast as + secondN a as

private theorem last_eq (f : Nat → Nat) (a b c : Nat) (l : List Nat) :
    (l.sublistsLen 1).countP (fun q => decide (a < c ∧ c < f (q.getD 0 0) ∧ f (q.getD 0 0) < b)) =
      if a < c ∧ c+1 < b then lastN b c (l.map f) else 0 := by
  induction l with
  | nil => simp [lastN]
  | cons d ds ih =>
    rw [List.sublistsLen_succ_cons, List.countP_append, ih]
    simp [lastN, List.getD, List.countP_cons]
    split_ifs <;> simp_all <;> omega

private theorem third_eq (f : Nat → Nat) (a b : Nat) (l : List Nat) :
    (l.sublistsLen 2).countP (fun q => decide (a < f (q.getD 0 0) ∧ f (q.getD 0 0) < f (q.getD 1 0) ∧ f (q.getD 1 0) < b)) =
      if a+2 < b then thirdN a b (l.map f) else 0 := by
  induction l with
  | nil => simp [thirdN]
  | cons c cs ih =>
    rw [List.sublistsLen_succ_cons, List.countP_append, ih, List.countP_map]
    have h := last_eq f a b (f c) cs
    refine (congrArg (_ + ·) h).trans ?_
    rw [List.map_cons, thirdN]
    split_ifs <;> omega

private theorem second_eq (f : Nat → Nat) (a : Nat) (l : List Nat) :
    (l.sublistsLen 3).countP (fun q => decide (a < f (q.getD 1 0) ∧ f (q.getD 1 0) < f (q.getD 2 0) ∧ f (q.getD 2 0) < f (q.getD 0 0))) = secondN a (l.map f) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.sublistsLen_succ_cons, List.countP_append, ih, List.countP_map, List.map_cons, secondN]
    exact congrArg (_ + ·) (third_eq f a (f b) bs)

private theorem fast_eq (f : Nat → Nat) (l : List Nat) :
    (l.sublistsLen 4).countP (fun q => decide (f (q.getD 0 0) < f (q.getD 2 0) ∧ f (q.getD 2 0) < f (q.getD 3 0) ∧ f (q.getD 3 0) < f (q.getD 1 0))) = occFast (l.map f) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.sublistsLen_succ_cons, List.countP_append, ih, List.countP_map, List.map_cons, occFast]
    exact congrArg (_ + ·) (second_eq f (f a) as)

theorem occ1423_fast (w : List Nat) : occ1423 w = occFast w := by
  refine (fast_eq (fun i => w.getD i 0) (List.range w.length)).trans (congrArg occFast ?_)
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp [List.getD, hi']

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem witness_count : occ1423 (rdl [1,8,7,6,5,4,3,9,2,10]) = 296 := by
  rw [occ1423_fast]
  decide +kernel

private theorem checked : (layeredWords 10).all (fun q => decide (occFast (rdl q) ≤ 294)) = true := by
  decide +kernel

theorem layered_count (q : List Nat) (hq : q ∈ layeredWords 10) : occ1423 (rdl q) ≤ 294 := by
  rw [occ1423_fast]
  exact of_decide_eq_true (List.all_eq_true.mp checked q hq)

#print axioms layered_count

#print axioms witness_count
end KrullPudwell
