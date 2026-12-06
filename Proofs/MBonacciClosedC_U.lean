import Proofs.MBonacciClosedC_Words

/-!
# Word facts about U for Problem 52 (module B)

Formalizes paper Lemma 2(a)-(c),(e) for the words U m n (paper u_{n+1}):
substitution recursion, palindromicity, reversed-suffix decomposition, the
middle-letter form for small indices and the small-index letter bound.
-/

namespace MBonacciCC

/-- Finite words U m n = u_{n+1}; U m 0 is empty. -/
def U (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => h m n ++ U m n

/-- Paper Lemma 2(a). -/
theorem U_subst (hm : 2 ≤ m) (n : ℕ) : U m (n + 1) = subst m (U m n) ++ [0] := by
  induction n with
  | zero =>
      change h m 0 = [0]
      rfl
  | succ n ih =>
      calc
        U m (n + 2) = subst m (h m n) ++ U m (n + 1) := by rfl
        _ = subst m (h m n) ++ (subst m (U m n) ++ [0]) := by rw [ih]
        _ = subst m (h m n ++ U m n) ++ [0] := by simp [subst_append]
        _ = subst m (U m (n + 1)) ++ [0] := by rfl
        _ = subst m (subst m (U m n) ++ [0]) ++ [0] := by rw [ih]
        _ = subst m (subst m (U m n)) ++ subst m [0] ++ [0] := by rw [subst_append]
        _ = subst m (U m (n + 1)) ++ [0] := by rw [ih]; rw [subst_append]

private theorem phi_rev_append (m a : ℕ) :
    [0] ++ (phi m a).reverse = phi m a ++ [0] := by
  rw [phi]
  by_cases h : a + 1 < m <;> simp [h]

private theorem subst_reverse_append (m : ℕ) : ∀ w : List ℕ,
    (subst m w ++ [0]).reverse = subst m w.reverse ++ [0] := by
  intro w
  induction w with
  | nil => simp [subst]
  | cons a t ih =>
      simp only [subst_cons]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append]
      rw [subst_append, subst_cons, subst_nil, List.append_nil]
      rw [List.append_assoc]
      change ([0] ++ (subst m t).reverse) ++ (phi m a).reverse =
        subst m t.reverse ++ (phi m a ++ [0])
      have hzero : [0] ++ (subst m t).reverse = subst m t.reverse ++ [0] := by simpa using ih
      rw [hzero, List.append_assoc, phi_rev_append]

/-- Paper Lemma 2(b): every U m n is a palindrome. -/
theorem U_pal (hm : 2 ≤ m) (n : ℕ) : (U m n).reverse = U m n := by
  induction n with
  | zero => simp [U]
  | succ n ih => rw [U_subst hm n, subst_reverse_append, ih]

/-- Paper Lemma 2(c): U_{n+1} = U_n ++ h_n^R. -/
theorem U_succ_rev (hm : 2 ≤ m) (n : ℕ) : U m (n + 1) = U m n ++ (h m n).reverse := by
  calc
    U m (n + 1) = h m n ++ U m n := by rfl
    _ = (h m n ++ U m n).reverse := (U_pal hm (n + 1)).symm
    _ = (U m n).reverse ++ (h m n).reverse := by rw [List.reverse_append]
    _ = U m n ++ (h m n).reverse := by rw [U_pal hm n]

theorem subst_prefix (m : ℕ) {a b : List ℕ} (h : a <+: b) :
    subst m a <+: subst m b := by
  rcases h with ⟨t, rfl⟩
  exact ⟨subst m t, (subst_append m a t).symm⟩

/-- Each finite word is a prefix of the next one (blueprint module A, h_prefix). -/
theorem h_prefix (hm : 2 ≤ m) (n : ℕ) : h m n <+: h m (n + 1) := by
  induction n with
  | zero =>
      refine ⟨[1], ?_⟩
      change [0, 1] = subst m [0]
      rw [show subst m [0] = phi m 0 by simp [subst]]
      simp [phi, show 1 < m by omega]
  | succ n ih =>
      simpa [h] using subst_prefix m ih

theorem h_eq_U_singleton (hm : 2 ≤ m) {n : ℕ} (hn : n ≤ m - 1) :
    h m n = U m n ++ [n] := by
  induction n with
  | zero =>
      rw [show h m 0 = [0] by rfl]
      rfl
  | succ n ih =>
      change subst m (h m n) = U m (n + 1) ++ [n + 1]
      rw [ih (by omega)]
      simp only [subst_append]
      rw [U_subst hm n]
      rw [show subst m [n] = phi m n by simp [subst]]
      rw [phi]
      rw [ite_eq_left (show n + 1 < m by omega)]
      simp [List.append_assoc]

/-- Paper Lemma 2(d) in the small-index range needed below; see lean-B.md. -/
theorem U_next_small (hm : 2 ≤ m) {n : ℕ} (hn : n < m) :
    U m n ++ [n % m] <+: h m (n + 2) := by
  have hnle : n ≤ m - 1 := by omega
  have hnmod : n % m = n := Nat.mod_eq_of_lt hn
  rw [hnmod, ← h_eq_U_singleton hm hnle]
  exact (h_prefix hm n).trans (h_prefix hm (n + 1))


/-- Paper Lemma 2(c) plus Lemma 1(a): U_{j+1} = U_j ++ [j] ++ U_j for j < m. -/
theorem U_mid (hm : 2 ≤ m) {n : ℕ} (hn : n ≤ m - 1) :
    U m (n + 1) = U m n ++ [n] ++ U m n := by
  rw [U_succ_rev hm n, h_eq_U_singleton hm hn]
  rw [List.reverse_append, U_pal hm n]
  simp

/-- Paper Lemma 2(e): for n <= m-1, every letter of U_n is at most n-1. -/
theorem U_le_small {m n : ℕ} (hnm : n ≤ m - 1) : ∀ a ∈ U m n, a + 1 ≤ n := by
  induction n with
  | zero => intro a ha; simp [U] at ha
  | succ n ih =>
      intro a ha
      change a ∈ h m n ++ U m n at ha
      simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · have ha' := h_le_small (m := m) (n := n) (by omega) a ha
        omega
      · have ha' := ih (by omega) a ha
        omega

end MBonacciCC
