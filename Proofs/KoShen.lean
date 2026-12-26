import Proofs.KoOrbit

/-!
# The two conjectures of Shen

`runs x s` is the sequence with run lengths `s` whose first letter is `x`, and `C v s t` is the
"torsion" `C_{m,n}(s, t)` of B. Shen (arXiv:1702.08156, Definition 2.2) for positive letters.
For arbitrary integer letters `act` is the map of Definition 3.6.
-/

namespace Kolakoski

open Equiv Function

/-- The sequence with run lengths `s`, whose first letter is `x`. -/
def runs : Bool → List ℕ → List Bool
  | _, [] => []
  | x, r :: s => List.replicate r x ++ runs (!x) s

/-- The `k`-th term of `C v s t` is the letter different from the last term of the expansion of
`s` by the first `k` terms of `t`. -/
def C (v : Bool → ℕ) : List ℕ → List Bool → List Bool
  | _, [] => []
  | s, x :: t => (!((runs x s).getLastD x)) :: C v ((runs x s).map v) t

variable {v : Bool → ℕ}

lemma runs_ne_nil (hv : ∀ b, 0 < v b) (x : Bool) (w : List Bool) (hw : w ≠ []) :
    runs x (w.map v) ≠ [] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons y w => simp [runs, (hv y).ne']

lemma runs_last (hv : ∀ b, 0 < v b) (w : List Bool) : ∀ (x d : Bool), w ≠ [] →
    (runs x (w.map v)).getLastD d = (x ^^ !w.length.bodd) := by
  induction w with
  | nil => intro x d h; exact absurd rfl h
  | cons y w ih =>
    intro x d _
    by_cases hw : w = []
    · subst hw
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (hv y).ne'
      simp [runs, hr, List.getLastD_eq_getLast?, List.getLast?_replicate]
    · have h := ih (!x) d hw
      have hn := runs_ne_nil hv (!x) w hw
      rw [List.getLastD_eq_getLast?] at h ⊢
      rw [List.map_cons, runs, List.getLast?_append_of_ne_nil _ hn, h, List.length_cons,
        Nat.bodd_succ]
      cases x <;> cases w.length.bodd <;> rfl

lemma S_runs (x : Bool) (w : List Bool) :
    S (fun b => (v b : ℤ)) x (w.map fun b => ((v b : ℤ), true))
      = (runs x (w.map v)).map fun b => ((v b : ℤ), true) := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih =>
    simp only [List.map_cons, S, runs, List.map_append, ih]
    simp [rep]

lemma C_eq_ev (hv : ∀ b, 0 < v b) (t : List Bool) : ∀ (k : ℕ) (w : List Bool), t.length ≤ k →
    w ≠ [] → C v (w.map v) t
      = ev (fun b => (v b : ℤ)) k (w.map fun b => ((v b : ℤ), true)) t := by
  have nil : ∀ (V : Bool → ℤ) k (w : Word), ev V k w [] = [] := by
    intro V k w
    induction w with
    | nil => rfl
    | cons l w ih =>
      have : lt V k l [] = [] := by unfold lt; cases k <;> split <;> rfl
      change ev V k w (lt V k l []) = []
      rw [this, ih]
  induction t with
  | nil => intro k w _ _; rw [nil]; rfl
  | cons x t ih =>
    intro k w hk hw
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [C, runs_last hv w x x hw, ih k _ (by simpa using hk) (runs_ne_nil hv x w hw), ev_cons,
      S_runs, List.length_map]
    congr 1
    cases x <;> cases w.length.bodd <;> rfl

lemma C_length (s : List ℕ) (t : List Bool) : (C v s t).length = t.length := by
  induction t generalizing s with
  | nil => rfl
  | cons x t ih => simp [C, ih]

lemma minimalPeriod_congr {f g : List Bool → List Bool} {x : List Bool}
    (h : ∀ m, f^[m] x = g^[m] x) : minimalPeriod f x = minimalPeriod g x := by
  apply Nat.dvd_antisymm <;> apply IsPeriodicPt.minimalPeriod_dvd
  · exact (h _).trans (isPeriodicPt_minimalPeriod g x)
  · exact (h _).symm.trans (isPeriodicPt_minimalPeriod f x)

/-- Shen's Conjecture 3.4 for a more general first argument: if `n > 0` is even and `q` is a
palindrome of even length over `{1, n}`, then the orbit of `1 ^ (2 * j + 1)` under
`C_{1,n}(1 q, -)` has length `2 ^ (j + 1)`. -/
theorem shen_general (n : ℕ) (hn : Even n) (h0 : 0 < n) (j : ℕ) (q : List Bool)
    (hq : q.reverse = q) (hl : Even q.length) :
    minimalPeriod (C (fun b => if b then 1 else n) (1 :: q.map fun b => if b then 1 else n))
      (List.replicate (2 * j + 1) true) = 2 ^ (j + 1) := by
  set v : Bool → ℕ := fun b => if b then 1 else n with hv
  have hv0 : ∀ b, 0 < v b := by intro b; cases b <;> simp [hv, h0]
  have ht : List.replicate (2 * j + 1) true = tt true j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [tt, ← ih]; rfl
  have main := period_ev (fun b => (v b : ℤ)) (Or.inl (by simp [hv])) (by simpa [hv] using hn) j
    (q.map fun b => ((v b : ℤ), true)) (by rw [← List.map_reverse, hq]) (by simpa using hl)
  have hd : decide ((v true : ℤ) = 1) = true := by simp [hv]
  rw [hd, ← ht] at main
  rw [← main]
  apply minimalPeriod_congr
  have key : ∀ m, (C v (1 :: q.map v))^[m] (List.replicate (2 * j + 1) true)
      = (ev (fun b => (v b : ℤ)) (2 * j + 1) (((v true : ℤ), true) ::
          q.map fun b => ((v b : ℤ), true)))^[m] (List.replicate (2 * j + 1) true)
      ∧ ((C v (1 :: q.map v))^[m] (List.replicate (2 * j + 1) true)).length = 2 * j + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply', iterate_succ_apply', C_length, ← ih.1]
      exact ⟨C_eq_ev hv0 _ (2 * j + 1) (true :: q) ih.2.le (by simp), ih.2⟩
  exact fun m => (key m).1

/-- **Shen's Conjecture 3.4.** -/
theorem shen_conjecture_3_4 (n : ℕ) (hn : Even n) (h0 : 0 < n) (j : ℕ) (hj : 0 < j) :
    minimalPeriod (C (fun b => if b then 1 else n) [1]) (List.replicate (2 * j - 1) true)
      = 2 ^ j := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact shen_general n hn h0 j [] rfl (by simp)

/-- Shen's Conjecture 3.4 for every even integer `n`, with the map of Definition 3.6. -/
theorem shen_conjecture_3_4_int (n : ℤ) (hn : Even n) (j : ℕ) (hj : 0 < j) :
    minimalPeriod (act (fun b => if b then 1 else n) (2 * j - 1) 1)
      (List.replicate (2 * j - 1) true) = 2 ^ j := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have ht : ∀ i, List.replicate (2 * i + 1) true = tt true i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [tt, ← ih]; rfl
  have h := period_ev (fun b => if b then (1 : ℤ) else n) (Or.inl rfl) (by simpa using hn) j []
    rfl (by simp)
  have hd : decide ((if (true : Bool) = true then (1 : ℤ) else n) = 1) = true := by simp
  rw [hd, ← ht] at h
  exact h

/-- The letters `-1` (`true`) and `n` (`false`). -/
def W (n : ℤ) (b : Bool) : ℤ := if b then -1 else n

/-- `v ^ i` for `v = (n, -1)`. -/
def vpow : ℕ → List Bool
  | 0 => []
  | i + 1 => false :: true :: vpow i

lemma tt_eq (j : ℕ) : tt false j = true :: vpow j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tt, ih]; rfl

lemma act_tt (n : ℤ) (j k : ℕ) (hk : 2 * j + 1 ≤ k) :
    act (W n) k (-1) (true :: vpow j) = vpow j ++ [false] := by
  induction j generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    change false :: (act (W n) k (W n true) ^ (-1 : ℤ)) [] = [false]
    rw [zpow_neg_one]
    cases k <;> rfl
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    have h := ih k (by omega)
    change false :: (act (W n) (k + 1) (W n true) ^ (-1 : ℤ)) (false :: true :: vpow j) = _
    rw [zpow_neg_one]
    change false :: true :: (act (W n) k (W n true) ^ (-(W n true))) (true :: vpow j) = _
    simp only [W, ite_true, neg_neg, zpow_one]
    rw [h]
    rfl

/-- **Shen's Conjecture 3.7**, for both sequences `-1 v ^ (j - 1)` and `v ^ (j - 1) n`. -/
theorem shen_conjecture_3_7 (n : ℤ) (hn : Even n) (j : ℕ) (hj : 0 < j) :
    minimalPeriod (act (W n) (2 * j - 1) (-1)) (true :: vpow (j - 1)) = 2 ^ j ∧
    minimalPeriod (act (W n) (2 * j - 1) (-1)) (vpow (j - 1) ++ [false]) = 2 ^ j := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := period_ev (W n) (Or.inr rfl) (by simpa [W] using hn) j [] rfl (by simp)
  have hd : decide (W n true = 1) = false := by simp [W]
  rw [hd, tt_eq] at h
  have h1 : minimalPeriod (act (W n) (2 * j + 1) (-1)) (true :: vpow j) = 2 ^ (j + 1) := h
  refine ⟨h1, ?_⟩
  change minimalPeriod (act (W n) (2 * j + 1) (-1)) (vpow j ++ [false]) = 2 ^ (j + 1)
  rw [← act_tt n j (2 * j + 1) le_rfl, minimalPeriod_apply, h1]
  exact minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [h1]; exact Nat.two_pow_pos _)

end Kolakoski
