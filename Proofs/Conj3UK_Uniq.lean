import Proofs.Conj3UK_G12
import Proofs.Conj3UK_TightDefs
import Proofs.Conj3_Main

/-!
# Beluhov Conjecture 3 uniqueness, even `alpha = 2k ≥ 4`, from table tightness

Existence (`exists_tour_conj3`) plus two-tour uniqueness (`keq_tours`, with G5 from
`kG5_of_tab`), in the original `(a, b)` form, assuming `kTabTight`.
-/

namespace Leaper

theorem kexists_rename {a b n a' b' m : ℕ} (h1 : a = a') (h2 : b = b') (h3 : n = m) :
    (∃ E : Finset (Sym2 (Fin n)), IsTour (piGraph a b n) E) →
    (∃ E : Finset (Sym2 (Fin m)), IsTour (piGraph a' b' m) E) := by
  intro h
  subst h1
  subst h2
  subst h3
  exact h

theorem kexistsUnique_rename {a b n a' b' m : ℕ} (h1 : a = a') (h2 : b = b') (h3 : n = m) :
    (∃! E : Finset (Sym2 (Fin n)), IsTour (piGraph a b n) E) →
    (∃! E : Finset (Sym2 (Fin m)), IsTour (piGraph a' b' m) E) := by
  intro h
  subst h1
  subst h2
  subst h3
  exact h

/-- `gcd(a, b) = 1` gives `gcd(a mod d, d) = 1` for `d = b - a`. -/
theorem kcop_rd {a b : ℕ} (hab : a < b) (hcop : Nat.Coprime a b) :
    Nat.Coprime (a % (b - a)) (b - a) := by
  have hb : b = (b - a) + a := by omega
  have h1 : Nat.Coprime a ((b - a) + a) := by rw [← hb]; exact hcop
  rw [Nat.coprime_add_self_right] at h1
  show Nat.gcd (a % (b - a)) (b - a) = 1
  rw [← Nat.gcd_rec]
  exact h1.symm

/-- Uniqueness for even `alpha = b / (b - a) ≥ 4`, given the table tightness `kTabTight`. -/
theorem unique_tour_K_of_tight (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0)
    (hr : b - a < 2 * (a % (b - a))) (hk4 : 4 ≤ b / (b - a))
    (htight : ∀ k d r : ℕ, 2 ≤ k → 0 < d → r < d → d < 2 * r → Nat.Coprime r d →
      kTabTight k d r) :
    ∃! E : Finset (Sym2 (Fin (2 * (b / (b - a)) * b - (b - a)))),
      IsTour (piGraph a b (2 * (b / (b - a)) * b - (b - a))) E := by
  have hcrd := kcop_rd hab hcop
  obtain ⟨k, hkk⟩ : ∃ k, b / (b - a) = 2 * k := ⟨b / (b - a) / 2, by omega⟩
  obtain ⟨ha, hb, -⟩ := k_param_eq k hab hb2 hkk
  have hd : 0 < b - a := by omega
  have hrin : a % (b - a) < b - a := Nat.mod_lt a hd
  have hk : 2 ≤ k := by omega
  have hn' : 2 * (b / (b - a)) * b - (b - a) =
      4 * k * (2 * k * (b - a) + a % (b - a)) - (b - a) := by
    have e : 2 * (2 * k) * b = 4 * k * (2 * k * (b - a) + a % (b - a)) := by rw [← hb]; ring
    rw [hkk]
    omega
  have hdr : ∃! E : Finset (Sym2 (Fin (4 * k * (2 * k * (b - a) + a % (b - a)) - (b - a)))),
      IsTour (piGraph ((2 * k - 1) * (b - a) + a % (b - a)) (2 * k * (b - a) + a % (b - a))
        (4 * k * (2 * k * (b - a) + a % (b - a)) - (b - a))) E := by
    obtain ⟨E0, hE0⟩ := exists_tour_conj3 a b hab hb2 hcop hev
    obtain ⟨E0', hE0'⟩ := kexists_rename ha hb hn' ⟨E0, hE0⟩
    exact ⟨E0', hE0', fun E hE => keq_tours hk hd hrin hr
      (fun F kk hbits => kG5_of_tab hk hd hrin hr hcrd hbits
        (htight k (b - a) (a % (b - a)) hk hd hrin hr hcrd))
      hE hE0'⟩
  exact kexistsUnique_rename ha.symm hb.symm hn'.symm hdr

end Leaper
