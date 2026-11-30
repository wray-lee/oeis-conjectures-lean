/-
# The companion equalities of Reznick (JIS 08.4.1): `4 ~ 5` and `6 ~ 9 ~ 11`

Reznick (J. Integer Seq. 11 (2008), Article 08.4.1) writes "It will be proved in [rez2] that
T(2^r;4,0) = T(2^r;5,0), T(2^r;6,0) = T(2^r;9,0) = T(2^r;11,0)"; [rez2] is cited as in
preparation, and we found no published proof. Same method as `Proofs.JIS_08_4_1`:
`ψ_5 = Σ c_j ψ_j` with `c = (-4, 4, 1, -3, 3)` for `d = 4, 5`, and `ψ_7 = Σ c_j ψ_j` with
`c = (-8, 8, 2, -4, 3, -3, 3)` for `d = 6, 9, 11`, checked by the kernel on explicit tables.
-/
import Proofs.JIS_08_4_1

namespace JIS0841

def lin5 (f : Nat → Int) : Int := -4 * f 0 + 4 * f 1 + 1 * f 2 - 3 * f 3 + 3 * f 4

theorem lin5_congr (f g : Nat → Int) (h : ∀ j, j < 5 → f j = g j) : lin5 f = lin5 g := by
  unfold lin5
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

theorem lin5_add (f g : Nat → Int) : lin5 (fun j => f j + g j) = lin5 f + lin5 g := by
  simp only [lin5]; ring

def lin7 (f : Nat → Int) : Int := -8 * f 0 + 8 * f 1 + 2 * f 2 - 4 * f 3 + 3 * f 4 - 3 * f 5 + 3 * f 6

theorem lin7_congr (f g : Nat → Int) (h : ∀ j, j < 7 → f j = g j) : lin7 f = lin7 g := by
  unfold lin7
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega)]

theorem lin7_add (f g : Nat → Int) : lin7 (fun j => f j + g j) = lin7 f + lin7 g := by
  simp only [lin7]; ring

theorem rec_all_gen (K : Nat) (lin : (Nat → Int) → Int)
    (h_congr : ∀ f g, (∀ j, j < K → f j = g j) → lin f = lin g)
    (h_add : ∀ f g, lin (fun j => f j + g j) = lin f + lin g)
    (d : Nat) (hd : 0 < d)
    (hK : ∀ t, t < d * d → AopIter d K (uVec d) t = lin (fun j => AopIter d j (uVec d) t)) :
    ∀ r t, t < d * d → AopIter d (r + K) (uVec d) t = lin (fun j => AopIter d (r + j) (uVec d) t) := by
  intro r
  induction r with
  | zero => intro t ht; simpa using hK t ht
  | succ r ih =>
    intro t ht
    have key : ∀ j, AopIter d (r + 1 + j) (uVec d) t
        = AopIter d (r + j) (uVec d) (Lc d t) + AopIter d (r + j) (uVec d) (Rc d t) := by
      intro j; rw [show r + 1 + j = (r + j) + 1 by omega]; rfl
    rw [show r + 1 + K = (r + K) + 1 by omega, AopIter_succ_apply,
      ih _ (Lc_lt d t hd ht), ih _ (Rc_lt d t hd ht), h_congr _ _ (fun j _ => key j), h_add]

theorem bridge_gen (K : Nat) (d : Nat) (hd : 0 < d) (Ps : Nat → List (List Int))
    (h0 : Ps 0 = tab d (uVec d)) (hs : ∀ k, k < K → Ps (k + 1) = step2 d (Ps k)) :
    ∀ k, k ≤ K → ∀ t, t < d * d → AopIter d k (uVec d) t = get2 d (Ps k) t := by
  intro k
  induction k with
  | zero => intro _ t ht; rw [h0, get2_tab d _ t hd ht]; rfl
  | succ k ih =>
    intro hk t ht
    rw [hs k (by omega), step2, get2_tab d _ t hd ht]
    show AopIter d k (uVec d) (Lc d t) + AopIter d k (uVec d) (Rc d t) = _
    rw [ih (by omega) _ (Lc_lt d t hd ht), ih (by omega) _ (Rc_lt d t hd ht)]

theorem hK_of_gen (K : Nat) (lin : (Nat → Int) → Int)
    (h_congr : ∀ f g, (∀ j, j < K → f j = g j) → lin f = lin g)
    (d : Nat) (hd : 0 < d) (Ps : Nat → List (List Int))
    (h0 : Ps 0 = tab d (uVec d)) (hs : ∀ k, k < K → Ps (k + 1) = step2 d (Ps k))
    (hl : Ps K = tab d (fun t => lin (fun j => get2 d (Ps j) t))) :
    ∀ t, t < d * d → AopIter d K (uVec d) t = lin (fun j => AopIter d j (uVec d) t) := by
  intro t ht
  have b := bridge_gen K d hd Ps h0 hs
  rw [b K le_rfl t ht, hl, get2_tab d _ t hd ht]
  exact h_congr _ _ (fun j hj => (b j (by omega) t ht).symm)

theorem pair_eq (d1 d2 K : Nat) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd1' : 1 < d1) (hd2' : 1 < d2)
    (Ps1 Ps2 : Nat → List (List Int))
    (h01 : Ps1 0 = tab d1 (uVec d1)) (h02 : Ps2 0 = tab d2 (uVec d2))
    (hs1 : ∀ k, k < K → Ps1 (k + 1) = step2 d1 (Ps1 k))
    (hs2 : ∀ k, k < K → Ps2 (k + 1) = step2 d2 (Ps2 k))
    (hfirst : ∀ k, k < K → get2 d1 (Ps1 k) 1 = get2 d2 (Ps2 k) 1)
    (lin : (Nat → Int) → Int)
    (h_congr : ∀ f g, (∀ j, j < K → f j = g j) → lin f = lin g)
    (h_add : ∀ f g, lin (fun j => f j + g j) = lin f + lin g)
    (hK1 : ∀ t, t < d1 * d1 → AopIter d1 K (uVec d1) t = lin (fun j => AopIter d1 j (uVec d1) t))
    (hK2 : ∀ t, t < d2 * d2 → AopIter d2 K (uVec d2) t = lin (fun j => AopIter d2 j (uVec d2) t)) :
    ∀ r, T (2^r) d1 0 = T (2^r) d2 0 := by
  have r1 := rec_all_gen K lin h_congr h_add d1 hd1 hK1
  have r2 := rec_all_gen K lin h_congr h_add d2 hd2 hK2
  have b1 := bridge_gen K d1 hd1 Ps1 h01 hs1
  have b2 := bridge_gen K d2 hd2 Ps2 h02 hs2
  intro r
  have hr : (T (2^r) d1 0 : Int) = (T (2^r) d2 0 : Int) := by
    rw [T_int (2^r) d1 hd1, T_int (2^r) d2 hd2, key d1 hd1 (uVec d1) r, key d2 hd2 (uVec d2) r]
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rw [p_zero d1 hd1', p_zero d2 hd2']
      have hd1sq : 1 < d1 * d1 := by
        have h1 : d1 * 1 < d1 * d1 := Nat.mul_lt_mul_of_pos_left hd1' (by omega)
        omega
      have hd2sq : 1 < d2 * d2 := by
        have h2 : d2 * 1 < d2 * d2 := Nat.mul_lt_mul_of_pos_left hd2' (by omega)
        omega
      by_cases h : r < K
      · rw [b1 r (by omega) 1 hd1sq, b2 r (by omega) 1 hd2sq]
        exact hfirst r h
      · obtain ⟨s, rfl⟩ : ∃ s, r = s + K := ⟨r - K, by omega⟩
        rw [r1 s 1 hd1sq, r2 s 1 hd2sq]
        have e : ∀ j, j < K → AopIter d1 (s + j) (uVec d1) 1 = AopIter d2 (s + j) (uVec d2) 1 := by
          intro j hj
          have hr2 := ih (s + j) (by omega)
          rw [p_zero d1 hd1', p_zero d2 hd2'] at hr2
          exact hr2
        exact h_congr _ _ e
  exact_mod_cast hr
def P4_0 : List (List Int) :=
  [[1, 1, 1, 1],
   [0, 0, 0, 0],
   [0, 0, 0, 0],
   [0, 0, 0, 0]]
def P4_1 : List (List Int) :=
  [[2, 1, 1, 1],
   [0, 0, 0, 1],
   [0, 0, 1, 0],
   [0, 1, 0, 0]]
def P4_2 : List (List Int) :=
  [[4, 1, 2, 1],
   [0, 0, 1, 1],
   [1, 1, 1, 1],
   [0, 1, 1, 0]]
def P4_3 : List (List Int) :=
  [[8, 1, 3, 1],
   [0, 2, 2, 1],
   [2, 2, 3, 2],
   [0, 1, 2, 2]]
def P4_4 : List (List Int) :=
  [[16, 3, 6, 3],
   [2, 4, 3, 1],
   [5, 3, 5, 3],
   [2, 1, 3, 4]]
def P4_5 : List (List Int) :=
  [[32, 7, 11, 7],
   [6, 6, 4, 5],
   [10, 4, 11, 4],
   [6, 5, 4, 6]]
def P5_0 : List (List Int) :=
  [[1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0]]
def P5_1 : List (List Int) :=
  [[2, 1, 1, 1, 1],
   [0, 0, 0, 0, 1],
   [0, 0, 0, 1, 0],
   [0, 0, 1, 0, 0],
   [0, 1, 0, 0, 0]]
def P5_2 : List (List Int) :=
  [[4, 1, 1, 1, 1],
   [0, 0, 1, 1, 1],
   [0, 1, 0, 1, 1],
   [0, 1, 1, 0, 1],
   [0, 1, 1, 1, 0]]
def P5_3 : List (List Int) :=
  [[8, 1, 1, 1, 1],
   [0, 2, 2, 2, 1],
   [0, 2, 2, 1, 2],
   [0, 2, 1, 2, 2],
   [0, 1, 2, 2, 2]]
def P5_4 : List (List Int) :=
  [[16, 3, 3, 3, 3],
   [2, 4, 3, 3, 1],
   [2, 3, 4, 1, 3],
   [2, 3, 1, 4, 3],
   [2, 1, 3, 3, 4]]
def P5_5 : List (List Int) :=
  [[32, 7, 7, 7, 7],
   [6, 6, 4, 4, 5],
   [6, 4, 6, 5, 4],
   [6, 4, 5, 6, 4],
   [6, 5, 4, 4, 6]]
def P6_0 : List (List Int) :=
  [[1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0]]
def P6_1 : List (List Int) :=
  [[2, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 1, 0],
   [0, 0, 0, 1, 0, 0],
   [0, 0, 1, 0, 0, 0],
   [0, 1, 0, 0, 0, 0]]
def P6_2 : List (List Int) :=
  [[4, 1, 1, 2, 1, 1],
   [0, 0, 0, 0, 1, 1],
   [0, 0, 2, 0, 1, 1],
   [1, 0, 0, 1, 0, 0],
   [0, 1, 1, 0, 2, 0],
   [0, 1, 1, 0, 0, 0]]
def P6_3 : List (List Int) :=
  [[8, 1, 3, 3, 3, 1],
   [0, 0, 0, 1, 1, 1],
   [2, 0, 2, 1, 1, 1],
   [2, 1, 1, 3, 1, 1],
   [2, 1, 1, 1, 2, 0],
   [0, 1, 1, 1, 0, 0]]
def P6_4 : List (List Int) :=
  [[16, 1, 5, 6, 5, 1],
   [0, 0, 2, 2, 1, 1],
   [4, 2, 2, 2, 5, 1],
   [5, 2, 2, 5, 2, 2],
   [4, 1, 5, 2, 2, 2],
   [0, 1, 1, 2, 2, 0]]
def P6_5 : List (List Int) :=
  [[32, 1, 7, 11, 7, 1],
   [0, 4, 4, 3, 3, 1],
   [6, 4, 10, 3, 9, 3],
   [10, 3, 3, 11, 3, 3],
   [6, 3, 9, 3, 10, 4],
   [0, 1, 3, 3, 4, 4]]
def P6_6 : List (List Int) :=
  [[64, 5, 17, 22, 17, 5],
   [4, 8, 6, 6, 5, 1],
   [16, 6, 18, 6, 13, 5],
   [21, 6, 6, 21, 6, 6],
   [16, 5, 13, 6, 18, 6],
   [4, 1, 5, 6, 6, 8]]
def P6_7 : List (List Int) :=
  [[128, 13, 35, 43, 35, 13],
   [12, 12, 12, 11, 7, 9],
   [34, 12, 26, 11, 33, 7],
   [42, 11, 11, 43, 11, 11],
   [34, 7, 33, 11, 26, 12],
   [12, 9, 7, 11, 12, 12]]
def P9_0 : List (List Int) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def P9_1 : List (List Int) :=
  [[2, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0]]
def P9_2 : List (List Int) :=
  [[4, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 1, 1],
   [0, 0, 0, 2, 0, 0, 1, 0, 0],
   [0, 1, 0, 0, 0, 1, 0, 1, 0],
   [0, 0, 1, 0, 1, 0, 0, 0, 1],
   [0, 0, 0, 1, 0, 0, 2, 0, 0],
   [0, 1, 1, 0, 1, 0, 0, 0, 0],
   [0, 1, 1, 0, 0, 1, 0, 0, 0]]
def P9_3 : List (List Int) :=
  [[8, 1, 1, 3, 1, 1, 3, 1, 1],
   [0, 0, 0, 1, 1, 0, 1, 1, 1],
   [0, 0, 0, 1, 0, 1, 1, 1, 1],
   [2, 1, 1, 2, 1, 1, 1, 1, 1],
   [0, 1, 0, 1, 0, 1, 1, 1, 0],
   [0, 0, 1, 1, 1, 0, 1, 0, 1],
   [2, 1, 1, 1, 1, 1, 2, 1, 1],
   [0, 1, 1, 1, 1, 0, 1, 0, 0],
   [0, 1, 1, 1, 0, 1, 1, 0, 0]]
def P9_4 : List (List Int) :=
  [[16, 1, 1, 5, 1, 1, 5, 1, 1],
   [0, 0, 2, 2, 1, 2, 2, 1, 1],
   [0, 2, 0, 2, 2, 1, 2, 1, 1],
   [4, 2, 2, 2, 2, 2, 5, 2, 2],
   [0, 1, 2, 2, 0, 1, 2, 1, 2],
   [0, 2, 1, 2, 1, 0, 2, 2, 1],
   [4, 2, 2, 5, 2, 2, 2, 2, 2],
   [0, 1, 1, 2, 1, 2, 2, 0, 2],
   [0, 1, 1, 2, 2, 1, 2, 2, 0]]
def P9_5 : List (List Int) :=
  [[32, 1, 1, 7, 1, 1, 7, 1, 1],
   [0, 4, 4, 3, 3, 4, 3, 3, 1],
   [0, 4, 4, 3, 4, 3, 3, 1, 3],
   [6, 3, 3, 10, 3, 3, 9, 3, 3],
   [0, 3, 4, 3, 4, 1, 3, 3, 4],
   [0, 4, 3, 3, 1, 4, 3, 4, 3],
   [6, 3, 3, 9, 3, 3, 10, 3, 3],
   [0, 3, 1, 3, 3, 4, 3, 4, 4],
   [0, 1, 3, 3, 4, 3, 3, 4, 4]]
def P9_6 : List (List Int) :=
  [[64, 5, 5, 17, 5, 5, 17, 5, 5],
   [4, 8, 6, 6, 5, 6, 6, 5, 1],
   [4, 6, 8, 6, 6, 5, 6, 1, 5],
   [16, 6, 6, 18, 6, 6, 13, 6, 6],
   [4, 5, 6, 6, 8, 1, 6, 5, 6],
   [4, 6, 5, 6, 1, 8, 6, 6, 5],
   [16, 6, 6, 13, 6, 6, 18, 6, 6],
   [4, 5, 1, 6, 5, 6, 6, 8, 6],
   [4, 1, 5, 6, 6, 5, 6, 6, 8]]
def P9_7 : List (List Int) :=
  [[128, 13, 13, 35, 13, 13, 35, 13, 13],
   [12, 12, 12, 11, 7, 12, 11, 7, 9],
   [12, 12, 12, 11, 12, 7, 11, 9, 7],
   [34, 11, 11, 26, 11, 11, 33, 11, 11],
   [12, 7, 12, 11, 12, 9, 11, 7, 12],
   [12, 12, 7, 11, 9, 12, 11, 12, 7],
   [34, 11, 11, 33, 11, 11, 26, 11, 11],
   [12, 7, 9, 11, 7, 12, 11, 12, 12],
   [12, 9, 7, 11, 12, 7, 11, 12, 12]]
def P11_0 : List (List Int) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def P11_1 : List (List Int) :=
  [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def P11_2 : List (List Int) :=
  [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
   [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0],
   [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1],
   [0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
   [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]]
def P11_3 : List (List Int) :=
  [[8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1],
   [0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1],
   [0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1],
   [0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1],
   [0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0],
   [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1],
   [0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1],
   [0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1],
   [0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0],
   [0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0]]
def P11_4 : List (List Int) :=
  [[16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 2, 2, 2, 1, 2, 2, 2, 1, 1],
   [0, 2, 0, 2, 2, 2, 2, 1, 2, 1, 1],
   [0, 2, 2, 0, 1, 1, 2, 2, 1, 2, 2],
   [0, 2, 2, 1, 0, 2, 2, 1, 2, 1, 2],
   [0, 1, 2, 1, 2, 0, 1, 2, 2, 2, 2],
   [0, 2, 2, 2, 2, 1, 0, 2, 1, 2, 1],
   [0, 2, 1, 2, 1, 2, 2, 0, 1, 2, 2],
   [0, 2, 2, 1, 2, 2, 1, 1, 0, 2, 2],
   [0, 1, 1, 2, 1, 2, 2, 2, 2, 0, 2],
   [0, 1, 1, 2, 2, 2, 1, 2, 2, 2, 0]]
def P11_5 : List (List Int) :=
  [[32, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 4, 4, 3, 3, 3, 4, 3, 3, 3, 1],
   [0, 4, 4, 3, 4, 3, 3, 3, 3, 1, 3],
   [0, 3, 3, 4, 3, 3, 4, 4, 1, 3, 3],
   [0, 3, 4, 3, 4, 3, 3, 1, 4, 3, 3],
   [0, 3, 3, 3, 3, 4, 1, 3, 4, 3, 4],
   [0, 4, 3, 4, 3, 1, 4, 3, 3, 3, 3],
   [0, 3, 3, 4, 1, 3, 3, 4, 3, 4, 3],
   [0, 3, 3, 1, 4, 4, 3, 3, 4, 3, 3],
   [0, 3, 1, 3, 3, 3, 3, 4, 3, 4, 4],
   [0, 1, 3, 3, 3, 4, 3, 3, 3, 4, 4]]
def P11_6 : List (List Int) :=
  [[64, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
   [4, 8, 6, 6, 6, 5, 6, 6, 6, 5, 1],
   [4, 6, 8, 6, 6, 6, 6, 5, 6, 1, 5],
   [4, 6, 6, 8, 5, 5, 6, 6, 1, 6, 6],
   [4, 6, 6, 5, 8, 6, 6, 1, 6, 5, 6],
   [4, 5, 6, 5, 6, 8, 1, 6, 6, 6, 6],
   [4, 6, 6, 6, 6, 1, 8, 6, 5, 6, 5],
   [4, 6, 5, 6, 1, 6, 6, 8, 5, 6, 6],
   [4, 6, 6, 1, 6, 6, 5, 5, 8, 6, 6],
   [4, 5, 1, 6, 5, 6, 6, 6, 6, 8, 6],
   [4, 1, 5, 6, 6, 6, 5, 6, 6, 6, 8]]
def P11_7 : List (List Int) :=
  [[128, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
   [12, 12, 12, 11, 11, 7, 12, 11, 11, 7, 9],
   [12, 12, 12, 11, 12, 11, 11, 7, 11, 9, 7],
   [12, 11, 11, 12, 7, 7, 12, 12, 9, 11, 11],
   [12, 11, 12, 7, 12, 11, 11, 9, 12, 7, 11],
   [12, 7, 11, 7, 11, 12, 9, 11, 12, 11, 12],
   [12, 12, 11, 12, 11, 9, 12, 11, 7, 11, 7],
   [12, 11, 7, 12, 9, 11, 11, 12, 7, 12, 11],
   [12, 11, 11, 9, 12, 12, 7, 7, 12, 11, 11],
   [12, 7, 9, 11, 7, 11, 11, 12, 11, 12, 12],
   [12, 9, 7, 11, 11, 12, 7, 11, 11, 12, 12]]



def Ps4 (k : Nat) : List (List Int) := [P4_0, P4_1, P4_2, P4_3, P4_4, P4_5].getD k []
def Ps5 (k : Nat) : List (List Int) := [P5_0, P5_1, P5_2, P5_3, P5_4, P5_5].getD k []
def Ps6 (k : Nat) : List (List Int) := [P6_0, P6_1, P6_2, P6_3, P6_4, P6_5, P6_6, P6_7].getD k []
def Ps9 (k : Nat) : List (List Int) := [P9_0, P9_1, P9_2, P9_3, P9_4, P9_5, P9_6, P9_7].getD k []
def Ps11 (k : Nat) : List (List Int) := [P11_0, P11_1, P11_2, P11_3, P11_4, P11_5, P11_6, P11_7].getD k []

theorem init4 : Ps4 0 = tab 4 (uVec 4) := by decide +kernel
theorem init5 : Ps5 0 = tab 5 (uVec 5) := by decide +kernel
theorem init6 : Ps6 0 = tab 6 (uVec 6) := by decide +kernel
theorem init9 : Ps9 0 = tab 9 (uVec 9) := by decide +kernel
theorem init11 : Ps11 0 = tab 11 (uVec 11) := by decide +kernel
theorem step4_0 : Ps4 1 = step2 4 (Ps4 0) := by decide +kernel
theorem step4_1 : Ps4 2 = step2 4 (Ps4 1) := by decide +kernel
theorem step4_2 : Ps4 3 = step2 4 (Ps4 2) := by decide +kernel
theorem step4_3 : Ps4 4 = step2 4 (Ps4 3) := by decide +kernel
theorem step4_4 : Ps4 5 = step2 4 (Ps4 4) := by decide +kernel
theorem step4 : ∀ k, k < 5 → Ps4 (k + 1) = step2 4 (Ps4 k) := by
  intro k hk
  match k, hk with
  | 0, _ => exact step4_0
  | 1, _ => exact step4_1
  | 2, _ => exact step4_2
  | 3, _ => exact step4_3
  | 4, _ => exact step4_4
theorem step5_0 : Ps5 1 = step2 5 (Ps5 0) := by decide +kernel
theorem step5_1 : Ps5 2 = step2 5 (Ps5 1) := by decide +kernel
theorem step5_2 : Ps5 3 = step2 5 (Ps5 2) := by decide +kernel
theorem step5_3 : Ps5 4 = step2 5 (Ps5 3) := by decide +kernel
theorem step5_4 : Ps5 5 = step2 5 (Ps5 4) := by decide +kernel
theorem step5 : ∀ k, k < 5 → Ps5 (k + 1) = step2 5 (Ps5 k) := by
  intro k hk
  match k, hk with
  | 0, _ => exact step5_0
  | 1, _ => exact step5_1
  | 2, _ => exact step5_2
  | 3, _ => exact step5_3
  | 4, _ => exact step5_4
theorem step6_0 : Ps6 1 = step2 6 (Ps6 0) := by decide +kernel
theorem step6_1 : Ps6 2 = step2 6 (Ps6 1) := by decide +kernel
theorem step6_2 : Ps6 3 = step2 6 (Ps6 2) := by decide +kernel
theorem step6_3 : Ps6 4 = step2 6 (Ps6 3) := by decide +kernel
theorem step6_4 : Ps6 5 = step2 6 (Ps6 4) := by decide +kernel
theorem step6_5 : Ps6 6 = step2 6 (Ps6 5) := by decide +kernel
theorem step6_6 : Ps6 7 = step2 6 (Ps6 6) := by decide +kernel
theorem step6 : ∀ k, k < 7 → Ps6 (k + 1) = step2 6 (Ps6 k) := by
  intro k hk
  match k, hk with
  | 0, _ => exact step6_0
  | 1, _ => exact step6_1
  | 2, _ => exact step6_2
  | 3, _ => exact step6_3
  | 4, _ => exact step6_4
  | 5, _ => exact step6_5
  | 6, _ => exact step6_6
theorem step9_0 : Ps9 1 = step2 9 (Ps9 0) := by decide +kernel
theorem step9_1 : Ps9 2 = step2 9 (Ps9 1) := by decide +kernel
theorem step9_2 : Ps9 3 = step2 9 (Ps9 2) := by decide +kernel
theorem step9_3 : Ps9 4 = step2 9 (Ps9 3) := by decide +kernel
theorem step9_4 : Ps9 5 = step2 9 (Ps9 4) := by decide +kernel
theorem step9_5 : Ps9 6 = step2 9 (Ps9 5) := by decide +kernel
theorem step9_6 : Ps9 7 = step2 9 (Ps9 6) := by decide +kernel
theorem step9 : ∀ k, k < 7 → Ps9 (k + 1) = step2 9 (Ps9 k) := by
  intro k hk
  match k, hk with
  | 0, _ => exact step9_0
  | 1, _ => exact step9_1
  | 2, _ => exact step9_2
  | 3, _ => exact step9_3
  | 4, _ => exact step9_4
  | 5, _ => exact step9_5
  | 6, _ => exact step9_6
theorem step11_0 : Ps11 1 = step2 11 (Ps11 0) := by decide +kernel
theorem step11_1 : Ps11 2 = step2 11 (Ps11 1) := by decide +kernel
theorem step11_2 : Ps11 3 = step2 11 (Ps11 2) := by decide +kernel
theorem step11_3 : Ps11 4 = step2 11 (Ps11 3) := by decide +kernel
theorem step11_4 : Ps11 5 = step2 11 (Ps11 4) := by decide +kernel
theorem step11_5 : Ps11 6 = step2 11 (Ps11 5) := by decide +kernel
theorem step11_6 : Ps11 7 = step2 11 (Ps11 6) := by decide +kernel
theorem step11 : ∀ k, k < 7 → Ps11 (k + 1) = step2 11 (Ps11 k) := by
  intro k hk
  match k, hk with
  | 0, _ => exact step11_0
  | 1, _ => exact step11_1
  | 2, _ => exact step11_2
  | 3, _ => exact step11_3
  | 4, _ => exact step11_4
  | 5, _ => exact step11_5
  | 6, _ => exact step11_6

theorem lin4 : Ps4 5 = tab 4 (fun t => lin5 (fun j => get2 4 (Ps4 j) t)) := by decide +kernel
theorem lin5_ : Ps5 5 = tab 5 (fun t => lin5 (fun j => get2 5 (Ps5 j) t)) := by decide +kernel
theorem lin6 : Ps6 7 = tab 6 (fun t => lin7 (fun j => get2 6 (Ps6 j) t)) := by decide +kernel
theorem lin9 : Ps9 7 = tab 9 (fun t => lin7 (fun j => get2 9 (Ps9 j) t)) := by decide +kernel
theorem lin11 : Ps11 7 = tab 11 (fun t => lin7 (fun j => get2 11 (Ps11 j) t)) := by decide +kernel
theorem first45 : ∀ k, k < 5 → get2 4 (Ps4 k) 1 = get2 5 (Ps5 k) 1 := by decide +kernel
theorem first69 : ∀ k, k < 7 → get2 6 (Ps6 k) 1 = get2 9 (Ps9 k) 1 := by decide +kernel
theorem first911 : ∀ k, k < 7 → get2 9 (Ps9 k) 1 = get2 11 (Ps11 k) 1 := by decide +kernel

theorem hK4 : ∀ t, t < 4 * 4 → AopIter 4 5 (uVec 4) t = lin5 (fun j => AopIter 4 j (uVec 4) t) :=
  hK_of_gen 5 lin5 lin5_congr 4 (by decide) Ps4 init4 step4 lin4
theorem hK5 : ∀ t, t < 5 * 5 → AopIter 5 5 (uVec 5) t = lin5 (fun j => AopIter 5 j (uVec 5) t) :=
  hK_of_gen 5 lin5 lin5_congr 5 (by decide) Ps5 init5 step5 lin5_
theorem hK6 : ∀ t, t < 6 * 6 → AopIter 6 7 (uVec 6) t = lin7 (fun j => AopIter 6 j (uVec 6) t) :=
  hK_of_gen 7 lin7 lin7_congr 6 (by decide) Ps6 init6 step6 lin6
theorem hK9 : ∀ t, t < 9 * 9 → AopIter 9 7 (uVec 9) t = lin7 (fun j => AopIter 9 j (uVec 9) t) :=
  hK_of_gen 7 lin7 lin7_congr 9 (by decide) Ps9 init9 step9 lin9
theorem hK11 : ∀ t, t < 11 * 11 → AopIter 11 7 (uVec 11) t = lin7 (fun j => AopIter 11 j (uVec 11) t) :=
  hK_of_gen 7 lin7 lin7_congr 11 (by decide) Ps11 init11 step11 lin11

theorem four_five : ∀ r, T (2^r) 4 0 = T (2^r) 5 0 :=
  pair_eq 4 5 5 (by decide) (by decide) (by decide) (by decide) Ps4 Ps5 init4 init5 step4 step5 first45 lin5 lin5_congr lin5_add hK4 hK5
theorem six_nine : ∀ r, T (2^r) 6 0 = T (2^r) 9 0 :=
  pair_eq 6 9 7 (by decide) (by decide) (by decide) (by decide) Ps6 Ps9 init6 init9 step6 step9 first69 lin7 lin7_congr lin7_add hK6 hK9
theorem nine_eleven : ∀ r, T (2^r) 9 0 = T (2^r) 11 0 :=
  pair_eq 9 11 7 (by decide) (by decide) (by decide) (by decide) Ps9 Ps11 init9 init11 step9 step11 first911 lin7 lin7_congr lin7_add hK9 hK11

#print axioms four_five
#print axioms six_nine
#print axioms nine_eleven

end JIS0841
