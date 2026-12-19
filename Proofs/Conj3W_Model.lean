import Proofs.Conj3W_Cols

namespace Leaper

/-- 0 至 9 按 L5 码递增编号，10 是唯一的 B。 -/
abbrev w3Letter := Fin 11
abbrev w3Word (d : ℕ) := Fin d → w3Letter

/-- true 表示 12，false 表示 01。 -/
def w3Left (l : w3Letter) : Bool := decide (l = 3 ∨ 7 ≤ l ∧ l < 10)
def w3Right (l : w3Letter) : Bool := decide (l ≠ 2 ∧ l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 9)
def w3Compat (l m : w3Letter) : Prop := w3Right l ≠ w3Left m

def w3Len (d r j : ℕ) := (d-r)/r + if j < (d-r)%r then 1 else 0

def w3At {d : ℕ} (W : w3Word d) (x : ℕ) : w3Letter :=
  if h : x < d then W ⟨x,h⟩ else 10

def w3Shape {d : ℕ} (r : ℕ) (W : w3Word d) : Prop :=
  ∀ x < d, (w3At W x = 10 ↔ d ≤ x+r)

def w3Legal {d : ℕ} (r : ℕ) (W : w3Word d) : Prop :=
  w3Shape r W ∧ ∀ x < d, w3Compat (w3At W x) (w3At W ((x+r)%d))

/-- 链首的虚拟前驱是 B，链尾是真实的 B；h=0 也有一次接口检查。 -/
def w3Chain (h : ℕ) (f : Fin h → Fin 10) : Prop :=
  let atPos := fun i => if hi : i < h then (f ⟨i,hi⟩).castSucc else (10 : w3Letter)
  ∀ i ≤ h, w3Compat (if i = 0 then 10 else atPos (i-1)) (atPos i)

/-- 每步的源高、目标高、进位。 -/
abbrev w3Spec := ℕ × ℕ × ℕ

def w3Steps (big : Bool) : List w3Spec :=
  if big then [(4,3,0),(3,3,0),(3,3,1),(3,3,0),(3,4,1),(4,3,0),(3,4,1)]
  else [(4,3,0),(3,3,0),(3,4,1),(4,3,0),(3,4,1)]

def w3Shift (big : Bool) := (3,4,1) :: (w3Steps big).dropLast

def w3Cut (d r x : ℕ) : ℕ → ℕ
  | 0 => x + (3*d+r)
  | k+1 => w3Col d r x k

/-- 第 2i 位选 +a，第 2i+1 位选 -b。 -/
def w3Masks (l : w3Letter) : List ℕ :=
  match l.val with
  | 0 => [26,185,8,62,133]
  | 1 => [26,185,4,59,161]
  | 2 => [26,185,4,55,133]
  | 3 => [26,181,1,62,133]
  | 4 => [22,173,32,59,161]
  | 5 => [22,173,32,55,133]
  | 6 => [22,173,16,31,161]
  | 7 => [22,157,8,62,133]
  | 8 => [22,157,4,59,161]
  | 9 => [22,157,4,55,133]
  | _ => [22,173,16,47,1,62,133]

/-- 在列 u、层 i、方向 s 上读边。s=0 为 +a，s=1 为 -b。 -/
def w3Selected {d : ℕ} (r : ℕ) (W : w3Word d) (u i s : ℕ) : Prop :=
  ∃ x < d, ∃ k m, (w3Masks (w3At W x))[k]? = some m ∧
    w3Cut d r x k = u ∧ i < 4 ∧ s < 2 ∧ m.testBit (2*i+s) = true

theorem w3_B : w3Left 10 = false ∧ w3Right 10 = true := by decide

theorem w3_size (l : w3Letter) :
    (w3Masks l).length = (w3Shift (decide (l = 10))).length := by
  revert l
  decide

#print axioms w3_B
#print axioms w3_size
end Leaper
