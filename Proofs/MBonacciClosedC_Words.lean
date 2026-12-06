import Proofs.MBonacciClosedC_Basic

/-!
# Word combinatorics for Problem 52 (module A)

Formalizes the substitution laws and the letter-bound facts from Lemma 1(b)(c)
of proof-main.md: subst append/length, the alphabet bound, head/count/last
facts for phi, h_head, h_lt, h_le_small, and no double letter in a single
phi block. The blueprint's off-by-one recursion and last-letter statements
do not match the fixed Basic definition and are not claimed here.
-/

namespace MBonacciCC

theorem subst_nil (m : ℕ) : subst m [] = [] := by rfl

theorem subst_cons (m a : ℕ) (w : List ℕ) : subst m (a :: w) = phi m a ++ subst m w := by
  rfl

theorem subst_append (m : ℕ) (u v : List ℕ) :
    subst m (u ++ v) = subst m u ++ subst m v := by
  simp [subst]

theorem subst_length (m : ℕ) (w : List ℕ) :
    (subst m w).length = (w.map (fun a => (phi m a).length)).sum := by
  simp [subst]

theorem phi_lt (m a : ℕ) (ha : a < m) : ∀ b ∈ phi m a, b < m := by
  intro b hb
  rw [phi] at hb
  by_cases h : a + 1 < m
  · simp [h] at hb
    rcases hb with rfl | rfl <;> omega
  · simp [h] at hb
    subst b
    omega

theorem phi_head_zero (m a : ℕ) : (phi m a).head? = some 0 := by
  rw [phi]
  split_ifs <;> rfl

theorem phi_count_zero (m a : ℕ) : (phi m a).count 0 = 1 := by
  rw [phi]
  split_ifs <;> rfl

theorem phi_last (m a : ℕ) :
    (phi m a).getLast? = some (if a + 1 < m then a + 1 else 0) := by
  rw [phi]
  split_ifs <;> rfl

theorem phi_length_pos (m a : ℕ) : 0 < (phi m a).length := by
  rw [phi]
  split_ifs <;> simp

private theorem phi_small (m n : ℕ) (hn : n + 1 < m) : phi m n = [0, n + 1] := by
  simp [phi, hn]

private theorem phi_pred_max (m : ℕ) (hm : 1 ≤ m) : phi m (m - 1) = [0] := by
  simp [phi]
  omega

theorem h_head (m n : ℕ) : (h m n).head? = some 0 := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
      cases hhn : h m n with
      | nil => simp [hhn] at ih
      | cons a l =>
          rw [h, hhn]
          simp [subst, phi_head_zero]

theorem h_lt (hm : 1 ≤ m) (n : ℕ) : ∀ a ∈ h m n, a < m := by
  induction n with
  | zero => intro a ha; simp [h] at ha; subst a; omega
  | succ n ih =>
      intro a ha
      rw [h] at ha
      simp only [subst, List.mem_flatMap] at ha
      rcases ha with ⟨b, hb, hphi⟩
      exact phi_lt m b (ih b hb) a hphi

theorem h_le_small {m n : ℕ} (hnm : n ≤ m - 1) : ∀ a ∈ h m n, a ≤ n := by
  induction n with
  | zero => intro a ha; simp [h] at ha; subst a; omega
  | succ n ih =>
      intro a ha
      rw [h] at ha
      simp only [subst, List.mem_flatMap] at ha
      rcases ha with ⟨b, hb, hphi⟩
      have hb_le : b ≤ n := ih (by omega) b hb
      rw [phi] at hphi
      split_ifs at hphi with hblt
      · simp [hblt] at hphi
        rcases hphi with ha | ha
        · subst a; omega
        · subst a; omega
      · simp [hblt] at hphi
        subst a
        omega

theorem phi_no_double (hm : 2 ≤ m) (a : ℕ) : ¬ ([m - 1, m - 1] <:+: phi m a) := by
  intro hsuf
  rcases hsuf with ⟨w, ht⟩
  rcases ht with ⟨t, ht⟩
  have hlen := congrArg List.length ht
  simp at hlen
  by_cases h : a + 1 < m
  · have hphi : (phi m a).length = 2 := by simp [phi, h]
    have hw0 : w.length = 0 := by omega
    have hwNil : w = [] := List.eq_nil_of_length_eq_zero hw0
    subst w
    rw [phi] at ht
    simp [h] at ht
    omega
  · have hphi : (phi m a).length = 1 := by simp [phi, h]
    omega

theorem subst_length_ge (m : ℕ) : ∀ w : List ℕ, w.length ≤ (subst m w).length := by
  intro w
  induction w with
  | nil => simp [subst]
  | cons a w ih =>
      rw [subst_cons, List.length_append]
      have hp := phi_length_pos m a
      have hlenw : (a :: w).length = w.length + 1 := rfl
      omega

end MBonacciCC
