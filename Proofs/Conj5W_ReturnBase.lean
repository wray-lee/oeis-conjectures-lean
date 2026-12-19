import Proofs.Conj5W_Routes
import Mathlib.Data.Nat.Bitwise

namespace Leaper

def w5Flat (ps : List w5Spec) (ms : List ℕ) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ k p m, ps[k]? = some p → ms[k]? = some m → ∀ i < p.1, ∀ s < 2,
    m.testBit (2*i+s) = true → f k i = f (k+1) (i+p.2.2-s)
def w5Arc (ps : List w5Spec) (ms : List ℕ) (u v : ℕ × ℕ) : Bool :=
  match ps[u.1]?, ms[u.1]? with
  | some p, some m => (List.range 2).any fun r =>
      decide (u.2 < p.1) && m.testBit (2*u.2+r) && (v == (u.1+1,u.2+p.2.2-r))
  | _, _ => false

theorem w5Arc_eq {ps ms f} (h : w5Flat ps ms f) {u v : ℕ × ℕ}
    (e : w5Arc ps ms u v = true) : f u.1 u.2 = f v.1 v.2 := by
  unfold w5Arc at e
  split at e
  · rename_i p m hp hm
    obtain ⟨r,hr,he⟩ := List.any_eq_true.mp e
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    rw [he.2]
    exact h _ _ _ hp hm _ he.1.1 _ (List.mem_range.mp hr) he.1.2
  · contradiction

def w5Walk (ps : List w5Spec) (ms : List ℕ) (v : ℕ × ℕ) :
    ℕ × ℕ → List (ℕ × ℕ) → Bool
  | u, [] => u == v
  | u, w::ws => (w5Arc ps ms u w || w5Arc ps ms w u) && w5Walk ps ms v w ws

theorem w5Walk_eq {ps ms f} (h : w5Flat ps ms f) {u v : ℕ × ℕ}
    {ws} (e : w5Walk ps ms v u ws = true) : f u.1 u.2 = f v.1 v.2 := by
  induction ws generalizing u with
  | nil => simp [w5Walk] at e; rw [e]
  | cons w ws ih =>
    simp only [w5Walk, Bool.and_eq_true, Bool.or_eq_true] at e
    refine Eq.trans ?_ (ih e.2)
    exact e.1.elim (w5Arc_eq h) (fun a => (w5Arc_eq h a).symm)

def w5Free (t : Fin 4) : ℕ := if t.val < 2 then 4 else 0

def w5Rep (t : Fin 4) (i : ℕ) : ℕ :=
  ([[0,0,2,2,4],[0,1,1,0,4],[0,1,1,3,3],[0,1,2,2,1]][t.val]?.getD [])[i]?.getD 0

def w5Pair (t : Fin 4) (f : ℕ → Bool) := ∀ i < 5, f i = f (w5Rep t i)

def w5Ports (l : w5Letter) (a b : ℕ → Bool) := w5Pair (w5Left l) a ∧ w5Pair (w5Right l) b ∧
  a (w5Free (w5Left l)) = b (w5Free (w5Right l))

def w5Root (l : w5Letter) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 = 0 then (0,w5Rep (w5Left l) x.2)
  else if x.2 = w5Free (w5Right l) then (0,w5Free (w5Left l)) else (1,w5Rep (w5Right l) x.2)

def w5Ends (z : List ℕ) : Prop := ∃ a ≤ 2, ∃ b ≤ 2, ∃ c ≤ 2, ∃ d ≤ 2, z = [1,a,b,c,d,1]

theorem w5G_ends_two {z : List ℕ} (h : w5Ends z) : 2 ≤ z.sum := by
  obtain ⟨a, _, b, _, c, _, d, _, rfl⟩ := h
  simp only [List.sum_cons, List.sum_nil]
  omega

theorem w5G_ends_sum2 {z : List ℕ} (h : w5Ends z) (hs : z.sum = 2) : z = [1,0,0,0,0,1] := by
  obtain ⟨a, _, b, _, c, _, d, _, rfl⟩ := h
  simp only [List.sum_cons, List.sum_nil] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
  rfl

def w5EndList : List (List ℕ) :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
    (List.range 3).flatMap fun c => (List.range 3).map fun d => [1,a,b,c,d,1]

theorem w5Ends_mem {z : List ℕ} : w5Ends z ↔ z ∈ w5EndList := by
  simp only [w5Ends, w5EndList, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ <;>
    exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, rfl⟩

def w5RetOK (b : Bool) (z y ms : List ℕ) : Bool :=
  z.sum + y.sum == 6 &&
  (!(z.sum == 2) || (!b && ms[1]? == some 0)) &&
  (!(z.sum == 3) || w5RunLF (w5Steps b).dropLast.dropLast.dropLast z ms.dropLast.dropLast.dropLast [1,1,1,1,1])

def w5RetOKF (b : Bool) (z y ms : List ℕ) : Bool :=
  z.sum + y.sum == 6 &&
  (!(z.sum == 2) || (!b && ms[1]? == some 0)) &&
  (!(z.sum == 3) || w5RunB (w5Steps b).dropLast.dropLast.dropLast z ms.dropLast.dropLast.dropLast [1,1,1,1,1])

end Leaper
