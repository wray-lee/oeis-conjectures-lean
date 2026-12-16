import Proofs.Leaper_Defs
import Proofs.Leaper_Bridge

/-!
# Definitions and bridge lemmas for `muDiv`

`muDiv a b` is the least positive size admitting a tour while `a + b` does not
divide the size. This module records the definition together with the two
interface lemmas (upper bound from a tour, lower bound from the absence of
tours below a threshold) and the 2-factor bridge used to feed the lower-bound
interface.
-/

namespace Leaper

/-- `muDiv a b`: the least positive integer `n` such that `a + b` does not divide
`n` and the projection graph `piGraph a b n` admits a tour, or `⊤` if no such
`n` exists. This is the quantity called `μDiv` in Section 10 ("Further Work")
of Beluhov's paper, where it is introduced as the smallest positive `n` with
`a + b ∤ n` for which `(a, b, n)` is Hamiltonian. The `⊤` value for the empty
case follows the complete-lattice convention for `sInf` on `WithTop ℕ`, as
with `muVar` above. -/
noncomputable def muDiv (a b : ℕ) : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ n : ℕ, x = n ∧ 0 < n ∧ ¬ (a + b) ∣ n ∧
    ∃ E : Finset (Sym2 (Fin n)), IsTour (piGraph a b n) E}

/-- `muDiv` upper interface: a tour at a positive non-multiple `n` gives
`muDiv a b ≤ ↑n`. Proved now: `↑n` lies in the defining set, and `sInf` is a
lower bound of the set (`WithTop.isGLB_sInf`). -/
theorem muDiv_le_of_tour {a b n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hn : 0 < n) (hnd : ¬ (a + b) ∣ n) (h : IsTour (piGraph a b n) E) :
    muDiv a b ≤ (n : WithTop ℕ) := by
  have hmem : (n : WithTop ℕ) ∈ {x : WithTop ℕ | ∃ m : ℕ, x = m ∧ 0 < m ∧
      ¬ (a + b) ∣ m ∧ ∃ F : Finset (Sym2 (Fin m)), IsTour (piGraph a b m) F} :=
    ⟨n, rfl, hn, hnd, E, h⟩
  exact sInf_le hmem

/-- `muDiv` lower interface: if no positive non-multiple below `N` admits a
tour, then `↑N ≤ muDiv a b`. Proved now via `IsGLB`: every member of the
defining set is `↑m` with `N ≤ m` (a smaller member would be a tour below `N`). -/
theorem le_muDiv_of_no_tour {a b N : ℕ}
    (hno : ∀ n : ℕ, 0 < n → n < N → ¬ (a + b) ∣ n →
      ∀ E : Finset (Sym2 (Fin n)), ¬ IsTour (piGraph a b n) E) :
    (N : WithTop ℕ) ≤ muDiv a b := by
  apply le_sInf
  rintro _ ⟨m, rfl, hm, hnd, E, htour⟩
  by_cases hmN : m < N
  · exact absurd htour (hno m hm hmN hnd E)
  · exact_mod_cast Nat.le_of_not_lt hmN

/-- `muDiv` equality interface: a tour at a positive non-multiple `N`, together
with no tour at any smaller positive non-multiple, gives `muDiv a b = ↑N`.
This is one application of each interface above. -/
theorem muDiv_eq_of {a b N : ℕ} (hN : 0 < N) (hnd : ¬ (a + b) ∣ N)
    (htour : ∃ E : Finset (Sym2 (Fin N)), IsTour (piGraph a b N) E)
    (hno : ∀ n : ℕ, 0 < n → n < N → ¬ (a + b) ∣ n →
      ∀ E : Finset (Sym2 (Fin n)), ¬ IsTour (piGraph a b n) E) :
    muDiv a b = (N : WithTop ℕ) := by
  obtain ⟨E, ht⟩ := htour
  exact le_antisymm (muDiv_le_of_tour hN hnd ht) (le_muDiv_of_no_tour hno)

/-- 2-factor bridge: a tour edge set is a 2-factor edge set, in the form used
throughout the bridge lemmas, namely every vertex has `degIn E v = 2` and
`E ⊆ (piGraph a b n).edgeFinset`. Hence the absence of any 2-factor edge set
at size `n` implies the absence of a tour at size `n`. -/
theorem no_tour_of_no_twoFactor {a b n : ℕ}
    (h : ∀ E : Finset (Sym2 (Fin n)), (∀ v : Fin n, degIn E v = 2) →
      E ⊆ (piGraph a b n).edgeFinset → False) :
    ∀ E : Finset (Sym2 (Fin n)), ¬ IsTour (piGraph a b n) E := by
  intro E hE
  exact h E (degEqTwo_of_tour hE) (tour_subset_edgeFinset hE)

end Leaper
