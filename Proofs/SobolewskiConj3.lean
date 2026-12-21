import Proofs.SobolewskiConj3_Core
import Proofs.SobolewskiConj3_Sum
import Proofs.SobolewskiConj3_Wit

/-! Sobolewski's Conjecture 3 for binary Thue-Morse fixed points. -/
namespace SobolewskiConj3

/-- The binary Thue-Morse word `t(i) = s_2(i) % 2`. -/
def thueMorse (i : ℕ) : ℕ := GTMAP.digitSum 2 i % 2

private theorem fixedResult (a : ℕ) (w : ℕ → ℕ) (hw : GTMAP.IsGTMFixedPoint 2 a w)
    (d : ℕ) (hd : 1 ≤ d) (c k : ℕ) (h : GTMAP.MonoAP w c d k) : Result d k := by
  have cnt : CountLaw := by
    intro q n hq ho hQ
    refine ⟨forbidden q n, ?_, forbidden_bound q n hq ho hQ⟩
    intro r hr
    simpa [forbidden,ds] using hr
  apply core cnt witness d hd c k
  rw [funext (GTMAP.isGTMFixedPoint_eq 2 a (by decide) w hw)] at h
  intro j hj
  exact Nat.ModEq.add_left_cancel' a (h j hj)

/-- Upper bound part of Sobolewski's Conjecture 3: for every difference
`d >= 1` and every binary Thue-Morse fixed point `w`, every monochromatic
arithmetic progression of difference `d` has length at most `d + 5`. -/
theorem thueMorse_ap_le_add_five (a : ℕ) (w : ℕ → ℕ) (hw : GTMAP.IsGTMFixedPoint 2 a w)
    (d : ℕ) (hd : 1 ≤ d) (c k : ℕ) (h : GTMAP.MonoAP w c d k) :
    k ≤ d + 5 := by
  rcases fixedResult a w hw d hd c k h with u|⟨u,_⟩ <;> omega

/-- Strict bound off the equality family: if `d >= 1` is not of the form
`2^k - 1` with `k >= 2` even, then every monochromatic arithmetic progression
of difference `d` has length at most `d + 4`. -/
theorem thueMorse_ap_le_add_four_of_not_even_mersenne (a : ℕ) (w : ℕ → ℕ)
    (hw : GTMAP.IsGTMFixedPoint 2 a w)
    (d : ℕ) (hd : 1 ≤ d)
    (hne : ¬ ∃ m : ℕ, 1 ≤ m ∧ d = 2 ^ (2 * m) - 1)
    (c k : ℕ) (h : GTMAP.MonoAP w c d k) :
    k ≤ d + 4 := by
  exact (fixedResult a w hw d hd c k h).resolve_right (fun t => hne t.2)

/-- Full statement of Sobolewski's Conjecture 3 (TCS 2024, arXiv:2204.05287,
Section 6, Conjecture 3): for every `d >= 1` and every binary Thue-Morse
fixed point `w`, every monochromatic arithmetic progression of difference `d`
has length at most `d + 5`, and length `d + 5` is attained if and only if
`d = 2^k - 1` for some even `k >= 2`. -/
theorem sobolewski_conjecture_3 (a : ℕ) (w : ℕ → ℕ) (hw : GTMAP.IsGTMFixedPoint 2 a w)
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ c k : ℕ, GTMAP.MonoAP w c d k → k ≤ d + 5) ∧
    ((∃ c : ℕ, GTMAP.MonoAP w c d (d + 5)) ↔ ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ d = 2 ^ k - 1) := by
  refine ⟨thueMorse_ap_le_add_five a w hw d hd, ?_, ?_⟩
  · rintro ⟨c,h⟩
    rcases fixedResult a w hw d hd c _ h with u|⟨_,m,hm,e⟩
    · omega
    exact ⟨2*m,by omega,⟨m,by omega⟩,e⟩
  · rintro ⟨k,hk,⟨m,hm⟩,e⟩
    have b := (GTMAP.gtm_ap_exact 2 k a (by decide) (by omega) w hw).1
    have z : 2 ∣ k := ⟨m,by omega⟩
    rw [GTMAP.maxAPLen, if_pos z, ← e, show 2^k+2*2=d+5 by omega] at b
    exact b

end SobolewskiConj3
