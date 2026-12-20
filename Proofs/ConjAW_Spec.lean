import Proofs.ConjAW_Defs

namespace ConjAW
abbrev Bits := List Bool
abbrev Links := List (Nat × Nat)

def strings : Nat → Nat → List Bits
  | 0, k => if k == 0 then [[]] else []
  | n+1, k => (strings n k).map (false :: ·) ++
      if k == 0 then [] else (strings n (k-1)).map (true :: ·)

def stage (A : Nat) (x : Bits) : Nat → Nat × Links
  | 0 => (0, [])
  | i+1 =>
    let (f,p) := stage A x i
    let j := 2*(i+1)
    let c := x[2*i + A%2]?.getD false
    (if c then 0 else j, (f+1, if c then j else 0) :: p.map fun (u,v) => (u+1,v+1))

def leftLinks (A : Nat) (x : Bits) := (stage A x (A/2)).2
def rightLinks (A : Nat) (x : Bits) : Links :=
  let w := 2*(A/2)
  (leftLinks A x.reverse).map fun (u,v) => (w-u,w-v)

def flood (p : Links) : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => flood p n (p.foldl (fun t e =>
    let mask := 2^e.1 ||| 2^e.2
    if t &&& mask == 0 then t else t ||| mask) s)

def joins (A : Nat) (r l : Links) : Bool :=
  let w := 2*(A/2)+1
  flood (r++l) w 1 == 2^w-1

def compat (A : Nat) (x y : Bits) := joins A (rightLinks A x) (leftLinks A y)

def boundary (A : Nat) := List.replicate (2*A-1) false

-- Merge prefixes by right pairing; letters are still accumulated one by one.
def advance (A : Nat) (v : List (Links × Nat)) : List (Links × Nat) :=
  let xs := strings (2*A-1) (A-1)
  ((xs.map (rightLinks A)).eraseDups).map fun r =>
    (r, ((xs.filter fun x => rightLinks A x == r).map fun x =>
      (v.map fun (p,k) => if joins A p (leftLinks A x) then k else 0).sum).sum)

def weights (A : Nat) : Nat → List (Links × Nat)
  | 0 => [(rightLinks A (boundary A),1)]
  | h+1 => advance A (weights A h)

def gA (A h : Nat) :=
  ((weights A h).map fun (p,k) => if joins A p (leftLinks A (boundary A)) then k else 0).sum

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem table2 : (List.range 5).map (gA 2) = [1,1,2,3,5] := by decide +kernel
theorem table3 : (List.range 5).map (gA 3) = [1,3,18,90,468] := by decide +kernel
theorem table4 : (List.range 5).map (gA 4) = [1,1,28,199,2017] := by decide +kernel
theorem table5 : (List.range 5).map (gA 5) = [1,5,325,9225,311225] := by decide +kernel
end ConjAW
