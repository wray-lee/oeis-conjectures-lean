import Proofs.Crazy205_Spec

namespace Crazy205Spec

def theta (n k d : Nat) := (d - 1 + n - (k - 1)) % n + 1

def omegaE (k : Nat) (E : List Nat) (d : Nat) :=
  E.getD ((E.idxOf d + (k - 1)) % E.length) d

def reduced (n k : Nat) (E : List Nat) (d : Nat) :=
  theta n k (if E.contains d then omegaE k E d else d)

def Single (n : Nat) (s : Nat → Nat) :=
  ∀ i, 1 ≤ i → i ≤ n → ∀ j, 1 ≤ j → j ≤ n → ∃ t, orbitIter s t i = j

def moveE (n k : Nat) (E : List Nat) := crazyStep n k (rFromE E) (fun _ => 1)

def ReturnLaw (n k : Nat) (E : List Nat) :=
  ∀ d, 1 ≤ d → d ≤ n → ∃ t, 0 < t ∧
    orbitIter (moveE n k E) t (d,d) = (reduced n k E d, reduced n k E d) ∧
    ∀ u, 0 < u → u < t → ∀ j, orbitIter (moveE n k E) u (d,d) ≠ (j,j)

example : moveE 15 7 [1,2,3,7,8] (10,10) = (4,4) := by decide
example : reduced 15 7 [1,2,3,7,8] 10 = 4 := by decide
example : [1,2,3,7,8].map (omegaE 7 [1,2,3,7,8]) = [2,3,7,8,1] := by decide

theorem orbit_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    orbitIter f (a+b) x = orbitIter f b (orbitIter f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

theorem reduced_bound {n k d : Nat} {E : List Nat} (hn : 0 < n) :
    1 ≤ reduced n k E d ∧ reduced n k E d ≤ n := by
  unfold reduced theta
  exact ⟨Nat.succ_pos _, Nat.mod_lt _ hn⟩

theorem compress {n k : Nat} {E : List Nat} (law : ReturnLaw n k E)
    (t d j : Nat) (hd : 1 ≤ d) (hd' : d ≤ n)
    (h : orbitIter (moveE n k E) t (d,d) = (j,j)) :
    ∃ u, orbitIter (reduced n k E) u d = j := by
  by_cases z : t = 0
  · subst t
    exact ⟨0, congrArg Prod.fst h⟩
  obtain ⟨a, ha, hit, first⟩ := law d hd hd'
  have le : a ≤ t := Nat.le_of_not_lt fun lt => first t (by omega) lt j h
  rw [← Nat.add_sub_of_le le, orbit_add, hit] at h
  have bd := reduced_bound (k := k) (E := E) (d := d) (n := n) (by omega)
  obtain ⟨u, hu⟩ := compress law (t-a) _ j bd.1 bd.2 h
  exact ⟨1+u, by rw [orbit_add]; exact hu⟩
termination_by t

theorem necessary {n k : Nat} {E : List Nat} (law : ReturnLaw n k E)
    (hk : 0 < k) (sol : SolvesE n k E) : Single n (reduced n k E) := by
  intro i hi hi' j hj hj'
  have diag (x : Nat) : Filled n k x x := by
    simp [Filled, filledB, Nat.add_sub_cancel_left, hk]
  obtain ⟨t, ht⟩ := sol.2.2 i i hi hi' hi hi' (diag i) j j hj hj' hj hj' (diag j)
  exact compress law t i j hi hi' ht

-- 空 E 时主对角可为单圈，但其他对角线与它不连通。
theorem empty_counter : Single 5 (reduced 5 3 []) ∧ ¬ SolvesE 5 3 [] := by
  have cycle : ∀ i j : Fin 5, ∃ t : Fin 5,
      orbitIter (reduced 5 3 []) t.val (i.val+1) = j.val+1 := by decide
  constructor
  · intro i hi hi' j hj hj'
    obtain ⟨t, ht⟩ := cycle ⟨i-1, by omega⟩ ⟨j-1, by omega⟩
    exact ⟨t.val, by simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using ht⟩
  · intro sol
    obtain ⟨t, ht⟩ := sol.2.2 1 1 (by decide) (by decide) (by decide) (by decide)
      rfl 2 1 (by decide) (by decide) (by decide) (by decide) rfl
    have step : ∀ i : Fin 5, ∃ j : Fin 5,
        moveE 5 3 [] (i.val+1,i.val+1) = (j.val+1,j.val+1) := by decide
    have inv (u : Nat) : ∃ i : Fin 5, orbitIter (moveE 5 3 []) u (1,1) = (i.val+1,i.val+1) := by
      induction u with
      | zero => exact ⟨0,rfl⟩
      | succ u ih =>
        obtain ⟨i,hi⟩ := ih
        rw [orbitIter,hi]
        exact step i
    obtain ⟨i,hi⟩ := inv t
    change orbitIter (moveE 5 3 []) t (1,1) = (2,1) at ht
    rw [hi, Prod.mk.injEq] at ht
    omega

#print axioms necessary
#print axioms empty_counter
end Crazy205Spec

namespace Crazy205Spec

def Meets (n k : Nat) (E : List Nat) :=
  ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → Filled n k i j →
    ∃ d a b, 1 ≤ d ∧ d ≤ n ∧ orbitIter (moveE n k E) a (i,j) = (d,d) ∧
      orbitIter (moveE n k E) b (d,d) = (i,j)

theorem expandOrbit {n k : Nat} {E : List Nat} (law : ReturnLaw n k E)
    (d : Nat) (hd : 1 ≤ d) (hd2 : d ≤ n) (u : Nat) :
    ∃ t, orbitIter (moveE n k E) t (d,d) =
      (orbitIter (reduced n k E) u d, orbitIter (reduced n k E) u d) := by
  induction u with
  | zero => exact ⟨0,rfl⟩
  | succ u ih =>
    obtain ⟨t,ht⟩ := ih
    have bd : 1 ≤ orbitIter (reduced n k E) u d ∧ orbitIter (reduced n k E) u d ≤ n := by
      cases u with
      | zero => exact ⟨hd,hd2⟩
      | succ v => rw [orbitIter]; exact reduced_bound (by omega)
    obtain ⟨a,_,ha,_⟩ := law _ bd.1 bd.2
    exact ⟨t+a, by rw [orbit_add, ht]; exact ha⟩

theorem reduction {n k : Nat} {E : List Nat} (hk : 0 < k) (law : ReturnLaw n k E)
    (meet : Meets n k E) : SolvesE n k E ↔ Single n (reduced n k E) := by
  refine ⟨necessary law hk, fun cycle => ⟨?_, fun _ _ _ => Or.inl rfl, ?_⟩⟩
  · intro i _ _
    unfold rFromE
    split <;> simp
  · intro i j hi hi2 hj hj2 h a b ha ha2 hb hb2 h2
    obtain ⟨d,x,_,hd,hd2,hx,_⟩ := meet i j hi hi2 hj hj2 h
    obtain ⟨e,_,y,he,he2,_,hy⟩ := meet a b ha ha2 hb hb2 h2
    obtain ⟨u,hu⟩ := cycle d hd hd2 e he he2
    obtain ⟨t,ht⟩ := expandOrbit law d hd hd2 u
    refine ⟨x+t+y, ?_⟩
    change orbitIter (moveE n k E) (x+t+y) (i,j) = (a,b)
    rw [orbit_add, orbit_add, hx, ht, hu, hy]

#print axioms reduction
end Crazy205Spec
