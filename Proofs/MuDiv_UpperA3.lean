import Proofs.MuDiv_UpperA2
import Proofs.MuDiv_Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Upper bound for `muDiv a b` when `α = b/(b-a) = 3`: Hamiltonian cycle at `n = 3S+d`

Construction (Scheme P3, paper proof-U Sec. 1-4): `S = a+b`, `d = b-a`,
`n* = 3S+d`, parameters `a = 2d+e`, `1 ≤ e < d`, `gcd(e,d)=1`.
With `u` inverse of `a` modulo `S` and `pos x = x*u % S`, vertices are in
pos coordinates `(r,t)`, value `r*S + t*a % S`; partial points `p_j = 3S+j`.
We build the explicit vertex sequence (read off the P3 cycle): a chain phase
through row 0 / row 1 segments, then `d` main blocks indexed by
`J = d-1, d-1-e, ... (mod d)`, each "A segment, `p_J`, B segment, row-1 segment".
We prove it is a permutation of `[0,n*)` with consecutive differences in
`{a,b}`, then feed `isTour_of_listCycle`. Generic `valRel2`/`posOf`/`omegaOf`
machinery is imported from `MuDiv_UpperA2`.
-/

namespace Leaper

/-! ## Generic: pos-interval segments -/

/-- Forward pos segment in row `r`: values `omegaOf` at `start, start+1, ..., start+(len-1)`. -/
def posSeg (S a r start len : ℕ) : List ℕ :=
  (List.range len).map (fun i => r * S + omegaOf S a (start + i))

/-- Backward pos segment: values at `start, start-1, ...` (caller gives
`start` large enough that no truncation occurs in the used range). -/
def posSegB (S a r start len : ℕ) : List ℕ :=
  (List.range len).map (fun i => r * S + omegaOf S a (start + S - i))

theorem posSeg_chain {S a b r start len : ℕ} (hS : 0 < S) (hS2 : S = a + b) :
    (posSeg S a r start len).IsChain (valRel2 a b) := by
  unfold posSeg
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
  have h1 : omegaOf S a (start + (i + 1)) = omegaOf S a ((start + i) + 1) := by
    have e : start + (i + 1) = (start + i) + 1 := by omega
    rw [e]
  rw [h1]
  obtain hrel := omegaOf_succ_rel (S := S) (a := a) (b := b) (t := start + i) hS hS2
  unfold valRel2 at hrel ⊢
  rcases hrel with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem posSegB_chain {S a b r start len : ℕ} (hS : 0 < S) (hS2 : S = a + b)
    (hlen : len ≤ start + S + 1) :
    (posSegB S a r start len).IsChain (valRel2 a b) := by
  unfold posSegB
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
  have hsucc : omegaOf S a (start + S - (i + 1) + 1) = omegaOf S a (start + S - i) := by
    have hSp : 0 < S := hS
    have e2 : start + S - (i + 1) + 1 = start + S - i := by omega
    rw [e2]
  obtain hrel := omegaOf_succ_rel (S := S) (a := a) (b := b) (t := start + S - (i + 1)) hS hS2
  rw [hsucc] at hrel
  unfold valRel2 at hrel ⊢
  rcases hrel with h | h | h | h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))

theorem posSeg_head {S a r start len : ℕ} (hlen : 0 < len) :
    (posSeg S a r start len).head? = some (r * S + omegaOf S a start) := by
  unfold posSeg
  rw [List.head?_map]
  have hne : ¬ len = 0 := by omega
  simp [List.head?_range, hne]

theorem posSeg_getLast {S a r start len : ℕ} (hlen : 0 < len) :
    (posSeg S a r start len).getLast? = some (r * S + omegaOf S a (start + (len - 1))) := by
  unfold posSeg
  rw [List.getLast?_map]
  have hne : ¬ len = 0 := by omega
  simp only [List.getLast?_range, hne, if_false, Option.map_some]

theorem posSegB_head {S a r start len : ℕ} (hlen : 0 < len) :
    (posSegB S a r start len).head? = some (r * S + omegaOf S a (start + S)) := by
  unfold posSegB
  rw [List.head?_map]
  have hne : ¬ len = 0 := by omega
  simp [List.head?_range, hne]

theorem posSegB_getLast {S a r start len : ℕ} (hlen : 0 < len) :
    (posSegB S a r start len).getLast? =
      some (r * S + omegaOf S a (start + S - (len - 1))) := by
  unfold posSegB
  rw [List.getLast?_map]
  have hne : ¬ len = 0 := by omega
  simp only [List.getLast?_range, hne, if_false, Option.map_some]

theorem posSeg_mem {S a r start len v : ℕ} :
    v ∈ posSeg S a r start len ↔
      ∃ i, i < len ∧ v = r * S + omegaOf S a (start + i) := by
  unfold posSeg
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mpr hi, rfl⟩

theorem posSegB_mem {S a r start len v : ℕ} :
    v ∈ posSegB S a r start len ↔
      ∃ i, i < len ∧ v = r * S + omegaOf S a (start + S - i) := by
  unfold posSegB
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mpr hi, rfl⟩

theorem posSeg_length {S a r start len : ℕ} :
    (posSeg S a r start len).length = len := by
  unfold posSeg
  simp

theorem posSegB_length {S a r start len : ℕ} :
    (posSegB S a r start len).length = len := by
  unfold posSegB
  simp

/-! ## α=3 arithmetic facts -/

/-- `α = 3` unfolding: from `b/(b-a) = 3`, `b < 2a`, `a < b`, coprime, get
`a = 2*(b-a) + e` with `1 ≤ e < b-a`, `e = a % (b-a)`. -/
theorem alpha3_facts {a b : ℕ} (hab : a < b) (hb2 : b < 2 * a) (hd : 2 ≤ b - a)
    (hcop : Nat.Coprime a b) (hα : b / (b - a) = 3) :
    a = 2 * (b - a) + a % (b - a) ∧ 1 ≤ a % (b - a) ∧ a % (b - a) < b - a := by
  set d := b - a with hd_def
  have hdpos : 0 < d := by omega
  have h1 : 3 * d ≤ b := by
    have h := Nat.div_mul_le_self b d
    rw [hα] at h
    omega
  have h2 : b < 4 * d := by
    have hmk : b % d < d := Nat.mod_lt _ hdpos
    have hdecomp : b = d * (b / d) + b % d := (Nat.div_add_mod b d).symm
    rw [hα] at hdecomp
    omega
  have hdecomp_a : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have hadiv : a / d = 2 := by
    have hge : 2 * d ≤ a := by omega
    have hlt2 : a < 3 * d := by omega
    have hdiv_lt : a / d < 3 := Nat.div_lt_of_lt_mul (by omega)
    have hdiv_ge : 2 ≤ a / d := by
      rw [Nat.le_div_iff_mul_le hdpos]
      omega
    omega
  have hed : 1 ≤ a % d := by
    by_contra hcon
    push_neg at hcon
    have h0 : a % d = 0 := by omega
    rw [hadiv, h0] at hdecomp_a
    have hdvd_a : d ∣ a := ⟨2, by omega⟩
    have hgcd_dvd : d ∣ Nat.gcd a b := Nat.dvd_gcd hdvd_a (by
      have hb : b = a + d := by omega
      rw [hb]
      exact Nat.dvd_add hdvd_a dvd_rfl)
    rw [hcop] at hgcd_dvd
    have h1dvd : d ≤ 1 := Nat.le_of_dvd (by norm_num) hgcd_dvd
    omega
  refine ⟨?_, hed, Nat.mod_lt _ hdpos⟩
  rw [hadiv] at hdecomp_a
  omega

theorem coprime_e_d {a b : ℕ} (hab : a < b) (hcop : Nat.Coprime a b) :
    Nat.Coprime (a % (b - a)) (b - a) := by
  have hdpos : 0 < b - a := by omega
  set d := b - a with hd_def
  have hdecomp : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have hqle : d * (a / d) ≤ a := by omega
  have hcop_ad : Nat.Coprime a d := by
    have hdvd : Nat.gcd a d ∣ b := by
      have h1 : Nat.gcd a d ∣ a := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd a d ∣ d := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd a d ∣ a + d := Nat.dvd_add h1 h2
      have hb : b = a + d := by omega
      rw [hb]
      exact h3
    have hdvd2 : Nat.gcd a d ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hdvd
    rw [hcop] at hdvd2
    exact Nat.dvd_one.mp hdvd2
  have hle1 : Nat.gcd (a % d) d ∣ Nat.gcd a d := by
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd (a % d) d ∣ a % d := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (a % d) d ∣ d * (a / d) :=
      Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _
    have h3 : Nat.gcd (a % d) d ∣ d * (a / d) + a % d := Nat.dvd_add h2 h1
    rwa [← hdecomp] at h3
  have hle2 : Nat.gcd a d ∣ Nat.gcd (a % d) d := by
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd a d ∣ a := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd a d ∣ d * (a / d) :=
      Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _
    have h3 : Nat.gcd a d ∣ a - d * (a / d) := Nat.dvd_sub h1 h2
    have h4 : a - d * (a / d) = a % d := by omega
    rwa [h4] at h3
  have heq := Nat.dvd_antisymm hle1 hle2
  unfold Nat.Coprime at hcop_ad ⊢
  rw [heq]
  exact hcop_ad

/-! ## omega closed forms at junction points -/

/-- `omegaOf` at `posOf x + k` matches the offset-side value when < S and ≡ mod S. -/
theorem omegaOf_pos_add {S a u x k : ℕ} (hua : u * a ≡ 1 [MOD S]) (hx : x < S) :
    omegaOf S a (posOf S u x + k) ≡ x + k * a [MOD S] := by
  have h1 : omegaOf S a (posOf S u x + k) ≡ omegaOf S a (posOf S u x) + k * a [MOD S] := by
    unfold omegaOf posOf
    calc ((x * u % S) + k) * a % S ≡ ((x * u % S) + k) * a [MOD S] := Nat.mod_modEq _ _
      _ = (x * u % S) * a + k * a := by ring
      _ ≡ (x * u % S) * a % S + k * a [MOD S] :=
          (Nat.ModEq.add_right (k * a) (Nat.mod_modEq ((x * u % S) * a) S)).symm
  have h2 : omegaOf S a (posOf S u x) ≡ x [MOD S] := omegaOf_posOf_modeq hua
  exact h1.trans (Nat.ModEq.add_right (k * a) h2)

theorem omegaOf_at_pos_add_eq {S a u x k y : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S])
    (hx : x < S) (hy : y < S) (hmod : x + k * a ≡ y [MOD S]) :
    omegaOf S a (posOf S u x + k) = y := by
  have h := omegaOf_pos_add (S := S) (a := a) (u := u) (x := x) (k := k) hua hx
  have h2 : omegaOf S a (posOf S u x + k) < S := omegaOf_lt hS
  rw [Nat.ModEq, Nat.mod_eq_of_lt h2] at h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hy] at hmod
  rw [h, hmod]

/-- `omegaOf` on an interval of length ≤ S is injective (needs coprimality via `u`). -/
theorem omegaOf_inj_interval {S a u : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S])
    {t₁ t₂ lo len : ℕ} (hlen : len ≤ S)
    (h1 : lo ≤ t₁) (h2 : t₁ < lo + len) (h3 : lo ≤ t₂) (h4 : t₂ < lo + len)
    (heq : omegaOf S a t₁ = omegaOf S a t₂) : t₁ = t₂ := by
  have hmodeq : t₁ * a ≡ t₂ * a [MOD S] := by
    unfold omegaOf at heq
    rw [Nat.ModEq]
    exact heq
  have hposmodeq : t₁ ≡ t₂ [MOD S] := by
    have hmul : (t₁ * a) * u ≡ (t₂ * a) * u [MOD S] := Nat.ModEq.mul_right u hmodeq
    have e1 : (t₁ * a) * u = t₁ * (u * a) := by ring
    have e2 : (t₂ * a) * u = t₂ * (u * a) := by ring
    rw [e1, e2] at hmul
    have step : ∀ x : ℕ, x * (u * a) ≡ x [MOD S] := by
      intro x
      calc x * (u * a) ≡ x * 1 [MOD S] := Nat.ModEq.mul_left x hua
        _ = x := by simp
    exact (step t₁).symm.trans (hmul.trans (step t₂))
  have hdiff : t₁ % S = t₂ % S := by
    rw [Nat.ModEq] at hposmodeq
    exact hposmodeq
  by_cases hle : t₁ ≤ t₂
  · have hsub : t₂ = t₁ + (t₂ - t₁) := by omega
    have hmod2 : t₂ % S = (t₁ % S + (t₂ - t₁) % S) % S := by
      conv_lhs => rw [hsub]
      rw [Nat.add_mod]
    have hdiff_lt : t₂ - t₁ < S := by omega
    have e1 : (t₂ - t₁) % S = t₂ - t₁ := Nat.mod_eq_of_lt hdiff_lt
    rw [e1] at hmod2
    by_cases hwrap : t₁ % S + (t₂ - t₁) < S
    · rw [Nat.mod_eq_of_lt hwrap] at hmod2
      omega
    · have e2 : (t₁ % S + (t₂ - t₁)) % S = t₁ % S + (t₂ - t₁) - S := by
        have hm1 : t₁ % S < S := Nat.mod_lt _ hS
        have hm2 : S ≤ t₁ % S + (t₂ - t₁) := by omega
        have hm3 : t₁ % S + (t₂ - t₁) < S + S := by omega
        have e3 : t₁ % S + (t₂ - t₁) = (t₁ % S + (t₂ - t₁) - S) + S := by omega
        conv_lhs => rw [e3]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e2] at hmod2
      have hm : t₂ % S = t₁ % S + (t₂ - t₁) - S := hmod2
      rw [← hdiff] at hm
      have hw : S ≤ t₁ % S + (t₂ - t₁) := by omega
      have hxx : t₂ - t₁ = S := by omega
      omega
  · have hsub : t₁ = t₂ + (t₁ - t₂) := by omega
    have hmod2 : t₁ % S = (t₂ % S + (t₁ - t₂) % S) % S := by
      conv_lhs => rw [hsub]
      rw [Nat.add_mod]
    have hdiff_lt : t₁ - t₂ < S := by omega
    have e1 : (t₁ - t₂) % S = t₁ - t₂ := Nat.mod_eq_of_lt hdiff_lt
    rw [e1] at hmod2
    by_cases hwrap : t₂ % S + (t₁ - t₂) < S
    · rw [Nat.mod_eq_of_lt hwrap] at hmod2
      omega
    · have e2 : (t₂ % S + (t₁ - t₂)) % S = t₂ % S + (t₁ - t₂) - S := by
        have hm1 : t₂ % S < S := Nat.mod_lt _ hS
        have hm2 : S ≤ t₂ % S + (t₁ - t₂) := by omega
        have hm3 : t₂ % S + (t₁ - t₂) < S + S := by omega
        have e3 : t₂ % S + (t₁ - t₂) = (t₂ % S + (t₁ - t₂) - S) + S := by omega
        conv_lhs => rw [e3]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e2] at hmod2
      have hm : t₁ % S = t₂ % S + (t₁ - t₂) - S := hmod2
      rw [← hdiff] at hm
      have hw : S ≤ t₂ % S + (t₁ - t₂) := by omega
      have hxx : t₁ - t₂ = S := by omega
      omega

theorem posSeg_nodup {S a u r start len : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S])
    (hlen : len ≤ S) : (posSeg S a r start len).Nodup := by
  unfold posSeg
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy hxy
  rw [List.mem_range] at hx hy
  have hoff : omegaOf S a (start + x) = omegaOf S a (start + y) := by
    have h1 : r * S + omegaOf S a (start + x) = r * S + omegaOf S a (start + y) := hxy
    omega
  have h := omegaOf_inj_interval (S := S) (a := a) (u := u) hS hua
    (t₁ := start + x) (t₂ := start + y) (lo := start) (len := len)
    (by omega) (by omega) (by omega) (by omega) (by omega) hoff
  omega

theorem posSegB_nodup {S a u r start len : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S])
    (hlen : len ≤ S) : (posSegB S a r start len).Nodup := by
  unfold posSegB
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy hxy
  rw [List.mem_range] at hx hy
  have hoff : omegaOf S a (start + S - x) = omegaOf S a (start + S - y) := by
    have h1 : r * S + omegaOf S a (start + S - x) = r * S + omegaOf S a (start + S - y) := hxy
    omega
  have h := omegaOf_inj_interval (S := S) (a := a) (u := u) hS hua
    (t₁ := start + S - x) (t₂ := start + S - y) (lo := start + S - len + 1) (len := len)
    hlen (by omega) (by omega) (by omega) (by omega) hoff
  omega

/-- Membership characterization of a forward segment in pos coordinates. -/
theorem mem_posSeg_iff {S a u r start len v : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S])
    (hlen : len ≤ S) (hr : v / S = r) (hv : v < (r + 1) * S) :
    v ∈ posSeg S a r start len ↔
      ∃ i, i < len ∧ posOf S u (v % S) = (start + i) % S := by
  constructor
  · intro hv2
    rw [posSeg_mem] at hv2
    obtain ⟨i, hi, rfl⟩ := hv2
    refine ⟨i, hi, ?_⟩
    have hmod : ((r * S + omegaOf S a (start + i)) % S) = omegaOf S a (start + i) := by
      have hlt : omegaOf S a (start + i) < S := omegaOf_lt hS
      have e : r * S + omegaOf S a (start + i) = omegaOf S a (start + i) + r * S := by ring
      rw [e, Nat.mul_comm r S, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hpos := posOf_omegaOf_modeq (S := S) (a := a) (u := u) (t := start + i) hua
    have hlt1 : posOf S u (omegaOf S a (start + i)) < S := posOf_lt hS
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1] at hpos
    exact hpos
  · rintro ⟨i, hi, hpos⟩
    rw [posSeg_mem]
    refine ⟨i, hi, ?_⟩
    have hmodv : v % S = omegaOf S a (start + i) := by
      have h1 : posOf S u (v % S) = (start + i) % S := hpos
      have h2 : posOf S u (omegaOf S a (start + i)) = (start + i) % S := by
        have hpos2 := posOf_omegaOf_modeq (S := S) (a := a) (u := u) (t := start + i) hua
        have hlt1 : posOf S u (omegaOf S a (start + i)) < S := posOf_lt hS
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1] at hpos2
        exact hpos2
      have h3 : (v % S) * u % S = omegaOf S a (start + i) * u % S := by
        unfold posOf at h1 h2
        rw [h1, h2]
      -- cancel u: both < S
      have hltv : v % S < S := Nat.mod_lt _ hS
      have hlto : omegaOf S a (start + i) < S := omegaOf_lt hS
      have hmodeq : (v % S) * u ≡ omegaOf S a (start + i) * u [MOD S] := by
        rw [Nat.ModEq]
        exact h3
      have hcong : v % S ≡ omegaOf S a (start + i) [MOD S] := by
        have hmul : (v % S) * u * a ≡ omegaOf S a (start + i) * u * a [MOD S] :=
          Nat.ModEq.mul_right a hmodeq
        have e1 : (v % S) * u * a = (v % S) * (u * a) := by ring
        have e2 : omegaOf S a (start + i) * u * a = omegaOf S a (start + i) * (u * a) := by ring
        rw [e1, e2] at hmul
        have step : ∀ x : ℕ, x * (u * a) ≡ x [MOD S] := by
          intro x
          calc x * (u * a) ≡ x * 1 [MOD S] := Nat.ModEq.mul_left x hua
            _ = x := by simp
        exact (step _).symm.trans (hmul.trans (step _))
      rw [Nat.ModEq, Nat.mod_eq_of_lt hltv, Nat.mod_eq_of_lt hlto] at hcong
      exact hcong
    have hdecomp : v = r * S + v % S := by
      have h1 : v = S * (v / S) + v % S := (Nat.div_add_mod v S).symm
      rw [hr] at h1
      have e : r * S = S * r := by ring
      rw [e]
      exact h1
    rw [hdecomp, hmodv]

/-- Membership characterization of a backward segment in pos coordinates. -/
theorem mem_posSegB_iff {S a u r start len v : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S])
    (hlen : len ≤ S) (hr : v / S = r) (hv : v < (r + 1) * S) :
    v ∈ posSegB S a r start len ↔
      ∃ i, i < len ∧ posOf S u (v % S) = (start + S - i) % S := by
  constructor
  · intro hv2
    rw [posSegB_mem] at hv2
    obtain ⟨i, hi, rfl⟩ := hv2
    refine ⟨i, hi, ?_⟩
    have hmod : ((r * S + omegaOf S a (start + S - i)) % S) = omegaOf S a (start + S - i) := by
      have hlt : omegaOf S a (start + S - i) < S := omegaOf_lt hS
      have e : r * S + omegaOf S a (start + S - i) = omegaOf S a (start + S - i) + r * S := by ring
      rw [e, Nat.mul_comm r S, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hpos := posOf_omegaOf_modeq (S := S) (a := a) (u := u) (t := start + S - i) hua
    have hlt1 : posOf S u (omegaOf S a (start + S - i)) < S := posOf_lt hS
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1] at hpos
    exact hpos
  · rintro ⟨i, hi, hpos⟩
    rw [posSegB_mem]
    refine ⟨i, hi, ?_⟩
    have hmodv : v % S = omegaOf S a (start + S - i) := by
      have h1 : posOf S u (v % S) = (start + S - i) % S := hpos
      have h2 : posOf S u (omegaOf S a (start + S - i)) = (start + S - i) % S := by
        have hpos2 := posOf_omegaOf_modeq (S := S) (a := a) (u := u) (t := start + S - i) hua
        have hlt1 : posOf S u (omegaOf S a (start + S - i)) < S := posOf_lt hS
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1] at hpos2
        exact hpos2
      have h3 : (v % S) * u % S = omegaOf S a (start + S - i) * u % S := by
        unfold posOf at h1 h2
        rw [h1, h2]
      have hltv : v % S < S := Nat.mod_lt _ hS
      have hlto : omegaOf S a (start + S - i) < S := omegaOf_lt hS
      have hmodeq : (v % S) * u ≡ omegaOf S a (start + S - i) * u [MOD S] := by
        rw [Nat.ModEq]
        exact h3
      have hcong : v % S ≡ omegaOf S a (start + S - i) [MOD S] := by
        have hmul : (v % S) * u * a ≡ omegaOf S a (start + S - i) * u * a [MOD S] :=
          Nat.ModEq.mul_right a hmodeq
        have e1 : (v % S) * u * a = (v % S) * (u * a) := by ring
        have e2 : omegaOf S a (start + S - i) * u * a =
            omegaOf S a (start + S - i) * (u * a) := by ring
        rw [e1, e2] at hmul
        have step : ∀ x : ℕ, x * (u * a) ≡ x [MOD S] := by
          intro x
          calc x * (u * a) ≡ x * 1 [MOD S] := Nat.ModEq.mul_left x hua
            _ = x := by simp
        exact (step _).symm.trans (hmul.trans (step _))
      rw [Nat.ModEq, Nat.mod_eq_of_lt hltv, Nat.mod_eq_of_lt hlto] at hcong
      exact hcong
    have hdecomp : v = r * S + v % S := by
      have h1 : v = S * (v / S) + v % S := (Nat.div_add_mod v S).symm
      rw [hr] at h1
      have e : r * S = S * r := by ring
      rw [e]
      exact h1
    rw [hdecomp, hmodv]

/-! ## ZMod casts for offset computations -/

theorem omegaOf_cast {S a t : ℕ} : (omegaOf S a t : ZMod S) = (t : ZMod S) * a := by
  unfold omegaOf
  rw [ZMod.natCast_mod, Nat.cast_mul]

theorem posOf_cast {S u x : ℕ} : (posOf S u x : ZMod S) = (x : ZMod S) * u := by
  unfold posOf
  rw [ZMod.natCast_mod, Nat.cast_mul]

theorem cast_eq_of_lt {S x y : ℕ} (hx : x < S) (hy : y < S)
    (h : (x : ZMod S) = (y : ZMod S)) : x = y := by
  have h2 := (ZMod.natCast_eq_natCast_iff' x y S).mp h
  have h3 : x % S = y % S := h2
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h3
  exact h3

theorem ua_cast {S a u : ℕ} (hua : u * a ≡ 1 [MOD S]) : (u : ZMod S) * (a : ZMod S) = 1 := by
  have h : ((u * a : ℕ) : ZMod S) = ((1 : ℕ) : ZMod S) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact hua
  rw [Nat.cast_one] at h
  rwa [Nat.cast_mul] at h

/-- Offset at `posOf x + S - i` (for `i ≤ posOf x + S`) equals the unique
`y < S` with cast `x - i*a`. -/
theorem omegaOf_posOf_add_S_sub_eq {S a u x i y : ℕ} (hS : 0 < S)
    (hua : u * a ≡ 1 [MOD S]) (hi : i ≤ posOf S u x + S) (hy : y < S)
    (hcast : (y : ZMod S) = (x : ZMod S) - (i : ZMod S) * a) :
    omegaOf S a (posOf S u x + S - i) = y := by
  have hlt : omegaOf S a (posOf S u x + S - i) < S := omegaOf_lt hS
  apply cast_eq_of_lt hlt hy
  rw [omegaOf_cast, hcast]
  have hS0 : (S : ZMod S) = 0 := ZMod.natCast_self S
  have hu1 : (u : ZMod S) * (a : ZMod S) = 1 := ua_cast hua
  have hcast2 : ((posOf S u x + S - i : ℕ) : ZMod S) =
      (posOf S u x : ZMod S) - (i : ZMod S) := by
    rw [Nat.cast_sub hi, Nat.cast_add, hS0, add_zero]
  rw [hcast2, posOf_cast]
  calc ((x : ZMod S) * u - (i : ZMod S)) * a
      = ((x : ZMod S) * u) * a - (i : ZMod S) * a := by ring
    _ = (x : ZMod S) - (i : ZMod S) * a := by
        have e2 : ((x : ZMod S) * u) * (a : ZMod S) =
            (x : ZMod S) * ((u : ZMod S) * a) := by ring
        rw [e2, hu1, mul_one]

/-- Offset at `posOf x + S - 1` via cast. -/
theorem omegaOf_posOf_sub_one_eq {S a u x y : ℕ} (hS : 0 < S)
    (hua : u * a ≡ 1 [MOD S]) (hy : y < S)
    (hcast : (y : ZMod S) = (x : ZMod S) - a) :
    omegaOf S a (posOf S u x + S - 1) = y := by
  have h := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := x) (i := 1) (y := y)
    hS hua (by omega) hy (by simpa using hcast)
  exact h

/-! ## kj / step / JF -/

/-- A-segment endpoint index: `kj J = d+e+J` if `J < d-e`, else `e+J`. -/
def kjOf (d e J : ℕ) : ℕ := if J < d - e then d + e + J else e + J

/-- Rotate block index by `-e mod d`. -/
def stepOf (d e J : ℕ) : ℕ := (J + (d - e)) % d

/-- Entry block index. -/
def jEntry (d e : ℕ) : ℕ := stepOf d e (d - e)

/-- Block index sequence: `JF s = (jEntry + s*(d-e)) % d`. -/
def JF (d e s : ℕ) : ℕ := (jEntry d e + s * (d - e)) % d

theorem kjOf_lt {d e J : ℕ} (hJ : J < d) (he : 1 ≤ e) (hed : e ≤ d) :
    kjOf d e J < 2 * d := by
  unfold kjOf
  by_cases h : J < d - e <;> simp [h] <;> omega

theorem kjOf_ge {d e J : ℕ} (hJ : J < d) (he : 1 ≤ e) (hed : e < d) :
    d ≤ kjOf d e J := by
  unfold kjOf
  by_cases h : J < d - e
  · simp [h]; omega
  · simp [h]; omega

theorem stepOf_lt {d e J : ℕ} (hdpos : 0 < d) : stepOf d e J < d :=
  Nat.mod_lt _ hdpos

theorem stepOf_eq {d e J : ℕ} (hdpos : 0 < d) (hJ : J < d) (he : e ≤ d) :
    stepOf d e J = if e ≤ J then J - e else J + (d - e) := by
  unfold stepOf
  by_cases h : e ≤ J
  · rw [if_pos h]
    have e1 : J + (d - e) = (J - e) + d := by omega
    rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : J - e < d)]
  · rw [if_neg h]
    exact Nat.mod_eq_of_lt (by omega)

theorem kjOf_stepOf {d e J : ℕ} (hJ : J < d) (hdpos : 0 < d) (he : 1 ≤ e) (hed : e < d) :
    kjOf d e (stepOf d e J) = d + J := by
  have hstep := stepOf_eq hdpos hJ (le_of_lt hed)
  by_cases hJe : e ≤ J
  · have hlt : J - e < d - e := by omega
    unfold kjOf
    rw [hstep, if_pos hJe, if_pos hlt]
    omega
  · have hge : ¬ (J + (d - e) < d - e) := by omega
    unfold kjOf
    rw [hstep, if_neg hJe, if_neg hge]
    omega

theorem kjOf_jEntry {d e : ℕ} (hdpos : 0 < d) (he : 1 ≤ e) (hed : e < d) :
    kjOf d e (jEntry d e) = 2 * d - e := by
  have hJc : d - e < d := by omega
  have h := kjOf_stepOf (J := d - e) hJc hdpos he hed
  show kjOf d e (stepOf d e (d - e)) = 2 * d - e
  rw [h]
  omega

theorem JF_lt {d e s : ℕ} (hdpos : 0 < d) : JF d e s < d := Nat.mod_lt _ hdpos

theorem JF_succ {d e s : ℕ} : JF d e (s + 1) = stepOf d e (JF d e s) := by
  unfold JF stepOf
  have e1 : jEntry d e + (s + 1) * (d - e) = (jEntry d e + s * (d - e)) + (d - e) := by ring
  rw [e1]
  have hmod : ∀ x y : ℕ, (x + y) % d = (x % d + y) % d := by
    intro x y
    have h1 : ((x % d) + y) % d = ((x % d) + (y % d)) % d := by
      rw [Nat.add_mod, Nat.mod_mod]
    have h2 : (x + y) % d = ((x % d) + (y % d)) % d := by
      rw [Nat.add_mod]
    rw [h2, h1]
  exact hmod _ _

theorem coprime_dm_e {d e : ℕ} (hcop : Nat.Coprime e d) (he : e ≤ d) :
    Nat.Coprime (d - e) d := by
  have h1 : Nat.Coprime d e := Nat.coprime_comm.mp hcop
  have h2 : Nat.Coprime (d - e) e := by
    have heq : d - e + e = d := by omega
    have h3 : Nat.Coprime (d - e + e) e := by
      rw [heq]
      exact h1
    rwa [Nat.coprime_add_self_left] at h3
  have h4 : Nat.Coprime (d - e) ((d - e) + e) := by
    have e1 : (d - e) + e = e + (d - e) := by ring
    rw [e1, Nat.coprime_add_self_right]
    exact h2
  have heq : (d - e) + e = d := by omega
  rwa [heq] at h4

theorem JF_inj {d e s₁ s₂ : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d) (he : e ≤ d)
    (h1 : s₁ < d) (h2 : s₂ < d) (h : JF d e s₁ = JF d e s₂) : s₁ = s₂ := by
  have hcop2 : Nat.Coprime (d - e) d := coprime_dm_e hcop he
  obtain ⟨v, hv1, -, -⟩ := exists_pos_inv (a := d - e) (S := d) hdpos hcop2
  have hv : v * (d - e) ≡ 1 [MOD d] := hv1
  have hmodeq : s₁ * (d - e) ≡ s₂ * (d - e) [MOD d] := by
    have hh : jEntry d e + s₁ * (d - e) ≡ jEntry d e + s₂ * (d - e) [MOD d] := by
      have hmod : (jEntry d e + s₁ * (d - e)) % d = (jEntry d e + s₂ * (d - e)) % d := h
      exact hmod
    have hcast : ((jEntry d e + s₁ * (d - e) : ℕ) : ZMod d) =
        ((jEntry d e + s₂ * (d - e) : ℕ) : ZMod d) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact hh
    have hcast2 : ((s₁ * (d - e) : ℕ) : ZMod d) = ((s₂ * (d - e) : ℕ) : ZMod d) := by
      have e : ((jEntry d e : ℕ) : ZMod d) + ((s₁ * (d - e) : ℕ) : ZMod d) =
          ((jEntry d e : ℕ) : ZMod d) + ((s₂ * (d - e) : ℕ) : ZMod d) := by
        rwa [Nat.cast_add, Nat.cast_add] at hcast
      exact add_left_cancel e
    rw [ZMod.natCast_eq_natCast_iff'] at hcast2
    exact hcast2
  have hmul : (s₁ * (d - e)) * v ≡ (s₂ * (d - e)) * v [MOD d] :=
    Nat.ModEq.mul_right v hmodeq
  have e1 : (s₁ * (d - e)) * v = s₁ * (v * (d - e)) := by ring
  have e2 : (s₂ * (d - e)) * v = s₂ * (v * (d - e)) := by ring
  rw [e1, e2] at hmul
  have step1 : s₁ * (v * (d - e)) ≡ s₁ [MOD d] := by
    calc s₁ * (v * (d - e)) ≡ s₁ * 1 [MOD d] := Nat.ModEq.mul_left s₁ hv
      _ = s₁ := by simp
  have step2 : s₂ * (v * (d - e)) ≡ s₂ [MOD d] := by
    calc s₂ * (v * (d - e)) ≡ s₂ * 1 [MOD d] := Nat.ModEq.mul_left s₂ hv
      _ = s₂ := by simp
  have hcong : s₁ ≡ s₂ [MOD d] := step1.symm.trans (hmul.trans step2)
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcong
  exact hcong

theorem JF_surj {d e J : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d) (he : e ≤ d) (hJ : J < d) :
    ∃ s, s < d ∧ JF d e s = J := by
  have himage_card : (Finset.image (JF d e) (Finset.range d)).card = d := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      exact JF_inj hdpos hcop he hx hy hxy
  have hsubset : Finset.image (JF d e) (Finset.range d) ⊆ Finset.range d := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨s, -, rfl⟩ := hx
    rw [Finset.mem_range]
    exact JF_lt hdpos
  have heq : Finset.image (JF d e) (Finset.range d) = Finset.range d := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [himage_card, Finset.card_range]
  have hmem : J ∈ Finset.image (JF d e) (Finset.range d) := by
    rw [heq, Finset.mem_range]
    exact hJ
  rw [Finset.mem_image] at hmem
  obtain ⟨s, hs, hseq⟩ := hmem
  rw [Finset.mem_range] at hs
  exact ⟨s, hs, hseq⟩


/-! ## Sorted breakpoints for row 0 (α=3) -/

/-- Breakpoint finset for row 0: `posOf (a+j)`, `j ∈ [d-e, d)`. -/
def bpFinset3 (S a u d e : ℕ) : Finset ℕ :=
  (Finset.Ico (d - e) d).image (fun j => posOf S u (a + j))

noncomputable def bpEmb3 {S a u d e : ℕ} (hinjcard : ∀ x y : ℕ, x ∈ Finset.Ico (d - e) d →
    y ∈ Finset.Ico (d - e) d → posOf S u (a + x) = posOf S u (a + y) → x = y)
    (he : e ≤ d) : Fin e ↪o ℕ :=
  (bpFinset3 S a u d e).orderEmbOfFin (by
    rw [bpFinset3, Finset.card_image_of_injOn, Nat.card_Ico]
    · omega
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
      exact hinjcard x y (Finset.mem_Ico.mpr hx) (Finset.mem_Ico.mpr hy) hxy)

/-! ## α=3 tour segments -/

/-- Row-0 wrapping segment `W`: pos interval `(Dk (e-1), Dk 0 + S]`. -/
def segW (S a : ℕ) (Dk : ℕ → ℕ) (e : ℕ) : List ℕ :=
  posSeg S a 0 (Dk (e - 1) + 1) (Dk 0 + S - Dk (e - 1))

/-- Row-0 segment `G_m`: pos interval `(Dk m, Dk (m+1)]`. -/
def segG (S a : ℕ) (Dk : ℕ → ℕ) (m : ℕ) : List ℕ :=
  posSeg S a 0 (Dk m + 1) (Dk (m + 1) - Dk m)

/-- Row-1 class-1 segment for breakpoint index `j`: from `posOf j` ascending, length 4. -/
def segR (S a u j : ℕ) : List ℕ :=
  posSeg S a 1 (posOf S u j) 4

/-- Char row-1 segment (class-4): from `posOf (d-e)` descending, length 4. -/
def seg1class4 (S a u d e : ℕ) : List ℕ :=
  posSegB S a 1 (posOf S u (d - e)) 4

/-- Main block A-segment for `J`. -/
def segA3 (S a u d e J : ℕ) : List ℕ :=
  posSegB S a 2 (posOf S u (kjOf d e J)) (if J < d - e then 3 else 5)

/-- Pair segment for `J`: ascending from `posOf (b+J)`, length 2. -/
def segPair3 (S a u b J : ℕ) : List ℕ :=
  posSeg S a 2 (posOf S u (b + J)) 2

/-- Row-1 segment inside a non-char main block `J`. -/
def seg1main (S a u b d e J : ℕ) : List ℕ :=
  if J < d - e + 1 then posSegB S a 1 (posOf S u (a + J)) 5
  else posSegB S a 1 (posOf S u (b + J)) 3

/-- Char row-1 segment (class-2): ascending from `posOf (a+(d-e))`, length 3. -/
def seg1class2 (S a u d e : ℕ) : List ℕ :=
  posSeg S a 1 (posOf S u (a + (d - e))) 3

/-- Non-char main block for `J`. -/
def blockMain (S a u b d e J : ℕ) : List ℕ :=
  segA3 S a u d e J ++ [3 * S + J] ++ segPair3 S a u b J ++ seg1main S a u b d e J

/-- Char block (`J = d-e`). -/
def blockChar (S a u b d e : ℕ) : List ℕ :=
  segA3 S a u d e (d - e) ++ [3 * S + (d - e)] ++ segPair3 S a u b (d - e) ++
    seg1class2 S a u d e

/-- `omegaOf` is periodic with period `S`. -/
theorem omegaOf_add_S {S a t : ℕ} : omegaOf S a (t + S) = omegaOf S a t := by
  unfold omegaOf
  rw [Nat.add_mul, Nat.add_mul_mod_self_left]

/-- ZMod cast computation: `((y : ℕ) : ZMod S) = (x : ZMod S) ± i * a` from
the explicit identity `x = 2d+e` forms. Helper: cast of a polynomial identity
modulo `S = 5d+2e`. -/
theorem cast_id {S d e : ℕ} (hS : S = 5 * d + 2 * e) :
    (5 : ZMod S) * d + 2 * e = 0 := by
  have h1 : ((5 * d + 2 * e : ℕ) : ZMod S) = 0 := by
    rw [← hS]
    exact ZMod.natCast_self S
  have h2 : ((5 * d + 2 * e : ℕ) : ZMod S) = (5 : ZMod S) * d + 2 * e := by
    push_cast
    ring
  rw [h2] at h1
  exact h1

theorem stepOf_inj {d e J₁ J₂ : ℕ} (hdpos : 0 < d) (h1 : J₁ < d) (h2 : J₂ < d)
    (he : e ≤ d) (h : stepOf d e J₁ = stepOf d e J₂) : J₁ = J₂ := by
  have e1 := stepOf_eq hdpos h1 he
  have e2 := stepOf_eq hdpos h2 he
  rw [e1, e2] at h
  by_cases hc1 : e ≤ J₁ <;> by_cases hc2 : e ≤ J₂ <;>
    simp [hc1, hc2] at h <;> omega

theorem JF_last {d e : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d) (he : e ≤ d)
    (hed : e < d) (he0 : 0 < e) : JF d e (d - 1) = d - e := by
  have hsucc := JF_succ (d := d) (e := e) (s := d - 1)
  have hd1 : d - 1 + 1 = d := by omega
  rw [hd1] at hsucc
  have hJF_d : JF d e d = JF d e 0 := by
    unfold JF
    have e1 : jEntry d e + d * (d - e) = (jEntry d e + 0 * (d - e)) + d * (d - e) := by ring
    rw [e1, Nat.add_mul_mod_self_left]
  rw [hJF_d] at hsucc
  have hJF0 : JF d e 0 = stepOf d e (d - e) := by
    unfold JF jEntry
    rw [zero_mul, add_zero, Nat.mod_eq_of_lt (stepOf_lt hdpos)]
  have hstep : stepOf d e (JF d e (d - 1)) = stepOf d e (d - e) := by
    rw [← hJF0, ← hsucc]
  have hdm : d - e < d := by omega
  exact stepOf_inj hdpos (JF_lt hdpos) hdm he hstep

theorem JF_ne_char {d e s : ℕ} (hdpos : 0 < d) (hcop : Nat.Coprime e d) (he : e ≤ d)
    (hed : e < d) (he0 : 0 < e) (hs : s < d - 1) : JF d e s ≠ d - e := by
  intro hcon
  have hlast := JF_last hdpos hcop he hed he0
  have heq : JF d e s = JF d e (d - 1) := by rw [hcon, hlast]
  have hinj := JF_inj hdpos hcop he (show s < d by omega) (show d - 1 < d by omega) heq
  omega

theorem kjOf_inj {d e J₁ J₂ : ℕ} (h1 : J₁ < d) (h2 : J₂ < d) (he : 1 ≤ e) (hed : e < d)
    (h : kjOf d e J₁ = kjOf d e J₂) : J₁ = J₂ := by
  unfold kjOf at h
  by_cases hc1 : J₁ < d - e <;> by_cases hc2 : J₂ < d - e <;>
    simp [hc1, hc2] at h <;> omega


set_option maxHeartbeats 1600000 in
theorem exists_tour_alpha3 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) (hα : b / (b - a) = 3) :
    ∃ E : Finset (Sym2 (Fin (3 * (a + b) + (b - a)))),
      IsTour (piGraph a b (3 * (a + b) + (b - a))) E := by
  set d := b - a with hd_def
  set S := a + b with hS_def
  set e := a % d with he_def
  have hdpos : 0 < d := by omega
  have hfacts := alpha3_facts hab hb2 hd hcop hα
  have ha_eq : a = 2 * d + e := hfacts.1
  have he1 : 1 ≤ e := hfacts.2.1
  have hed : e < d := hfacts.2.2
  have hb_eq : b = a + d := by omega
  have hSpos : 0 < S := by omega
  have hSeq : S = 5 * d + 2 * e := by omega
  have hcopS : Nat.Coprime a S := coprime_add hcop
  obtain ⟨u, hu1, -, hinj⟩ := exists_pos_inv hSpos hcopS
  have hua : u * a ≡ 1 [MOD S] := by
    rw [Nat.ModEq]
    exact hu1
  have hcop_ed : Nat.Coprime e d := coprime_e_d hab hcop
  have hltS : ∀ x : ℕ, x < d → a + x < S := by intro x hx; omega
  -- e*u % S = 5 and d*u cast = -2 in ZMod
  have heu_cast : (e : ZMod S) * u = 5 := by
    have h1 : ((5 * a : ℕ) : ZMod S) = (e : ZMod S) := by
      rw [ZMod.natCast_eq_natCast_iff']
      have h5a : 5 * a = e + 2 * S := by omega
      have hmodeq : (5 * a) % S = e % S := by
        rw [h5a, show e + 2 * S = e + S + S from by ring, Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : e < S)]
      exact hmodeq
    have h2 : ((5 * a : ℕ) : ZMod S) * u = 5 := by
      have hua1 : (u : ZMod S) * a = 1 := ua_cast hua
      calc ((5 * a : ℕ) : ZMod S) * u = (5 : ZMod S) * (a : ZMod S) * u := by push_cast; ring
        _ = (5 : ZMod S) * ((u : ZMod S) * a) := by ring
        _ = 5 := by rw [hua1]; ring
    have h2' : ((5 * a : ℕ) : ZMod S) * u = (e : ZMod S) * u := by rw [h1]
    rw [h2] at h2'
    exact h2'.symm
  have hdu_cast : (d : ZMod S) * u = -2 := by
    have hSd := cast_id hSeq
    have hua1 : (u : ZMod S) * a = 1 := ua_cast hua
    have ha_cast : (a : ZMod S) = 2 * d + e := by
      have := congrArg (fun x : ℕ => (x : ZMod S)) ha_eq
      push_cast at this
      exact this
    have h2 : (5 : ZMod S) * ((d : ZMod S) * u) + 2 * ((e : ZMod S) * u) = 0 := by
      have e1 : ((5 * d + 2 * e : ℕ) : ZMod S) * u = 0 := by
        rw [← hSeq]
        simp [ZMod.natCast_self]
      calc (5 : ZMod S) * ((d : ZMod S) * u) + 2 * ((e : ZMod S) * u)
          = ((5 * d + 2 * e : ℕ) : ZMod S) * u := by push_cast; ring
        _ = 0 := e1
    rw [heu_cast] at h2
    have h3 : (2 : ZMod S) * ((d : ZMod S) * u) = -4 := by
      have e2 : (a : ZMod S) * u = 1 := by
        have := hua1
        calc (a : ZMod S) * u = (u : ZMod S) * a := by ring
          _ = 1 := this
      rw [ha_cast] at e2
      have e3 : (2 * (d : ZMod S) + e) * u = 1 := e2
      have e4 : (2 : ZMod S) * ((d : ZMod S) * u) + (e : ZMod S) * u = 1 := by
        calc (2 : ZMod S) * ((d : ZMod S) * u) + (e : ZMod S) * u
            = (2 * (d : ZMod S) + e) * u := by ring
          _ = 1 := e3
      rw [heu_cast] at e4
      have e5 : (2 : ZMod S) * ((d : ZMod S) * u) + 5 = 1 := e4
      calc (2 : ZMod S) * ((d : ZMod S) * u) = (2 : ZMod S) * ((d : ZMod S) * u) + 5 - 5 := by ring
        _ = 1 - 5 := by rw [e5]
        _ = -4 := by norm_num
    have h4 : (4 : ZMod S) * ((d : ZMod S) * u) = -8 := by
      calc (4 : ZMod S) * ((d : ZMod S) * u) = 2 * ((2 : ZMod S) * ((d : ZMod S) * u)) := by ring
        _ = 2 * (-4) := by rw [h3]
        _ = -8 := by norm_num
    have h5 : (d : ZMod S) * u = 5 * ((d : ZMod S) * u) - 4 * ((d : ZMod S) * u) := by ring
    have h6 : (d : ZMod S) * u = -2 := by
      have e5 : (5 : ZMod S) * ((d : ZMod S) * u) = -10 := by
        have e6 : (5 : ZMod S) * ((d : ZMod S) * u) + 2 * 5 = 0 := h2
        calc (5 : ZMod S) * ((d : ZMod S) * u) = (5 : ZMod S) * ((d : ZMod S) * u) + 2 * 5 - 2 * 5 := by ring
          _ = 0 - 2 * 5 := by rw [e6]
          _ = -10 := by norm_num
      calc (d : ZMod S) * u = 5 * ((d : ZMod S) * u) - 4 * ((d : ZMod S) * u) := h5
        _ = -10 - (-8) := by rw [e5, h4]
        _ = -2 := by norm_num
    exact h6
  have hM : posOf S u (a + (d - e)) = S - 6 := by
    have h3d : a + (d - e) = 3 * d := by omega
    rw [h3d]
    unfold posOf
    apply cast_eq_of_lt (Nat.mod_lt _ hSpos) (by omega)
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
    have e1 : ((S - 6 : ℕ) : ZMod S) = -6 := by
      have hS6 : 6 ≤ S := by omega
      rw [Nat.cast_sub hS6]
      simp [ZMod.natCast_self]
    rw [e1]
    have e2 : ((3 : ℕ) : ZMod S) * (d : ZMod S) * u = 3 * ((d : ZMod S) * u) := by ring
    rw [e2, hdu_cast]
    norm_num
  -- sorted breakpoints for row 0
  have hinj_bp : ∀ x y : ℕ, x ∈ Finset.Ico (d - e) d → y ∈ Finset.Ico (d - e) d →
      posOf S u (a + x) = posOf S u (a + y) → x = y := by
    intro x y hx hy hxy
    rw [Finset.mem_Ico] at hx hy
    have h1 : (a + x) * u % S = (a + y) * u % S := hxy
    have hmodeq : (a + x) * u ≡ (a + y) * u [MOD S] := h1
    have h2 := hinj (a + x) (a + y) hmodeq
    have h3 : (a + x) % S = (a + y) % S := h2
    rw [Nat.mod_eq_of_lt (hltS x hx.2), Nat.mod_eq_of_lt (hltS y hy.2)] at h3
    omega
  set emb := bpEmb3 (S := S) (a := a) (u := u) (d := d) (e := e) hinj_bp (le_of_lt hed) with hemb
  have hemb_mem : ∀ k : Fin e, emb k ∈ bpFinset3 S a u d e := fun k =>
    Finset.orderEmbOfFin_mem _ _ k
  set Dk : ℕ → ℕ := fun m => if h : m < e then emb ⟨m, h⟩ else 0 with hDk
  have hDk_def : ∀ m (h : m < e), Dk m = emb ⟨m, h⟩ := by
    intro m h
    rw [hDk]
    simp only [h, dif_pos]
  have hDk_lt : ∀ m, m < e → Dk m < S := by
    intro m hm
    rw [hDk_def m hm]
    have hmem := hemb_mem ⟨m, hm⟩
    rw [bpFinset3, Finset.mem_image] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    rw [← hj]
    exact posOf_lt hSpos
  have hDk_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → m₂ < e → Dk m₁ ≤ Dk m₂ := by
    intro m₁ m₂ hm h2
    have h1 : m₁ < e := by omega
    rw [hDk_def m₁ h1, hDk_def m₂ h2]
    by_cases heq : m₁ = m₂
    · subst heq; exact le_rfl
    · have hlt : emb ⟨m₁, h1⟩ < emb ⟨m₂, h2⟩ :=
        emb.strictMono (show (⟨m₁, h1⟩ : Fin e) < ⟨m₂, h2⟩ by
          rw [Fin.lt_def]; simp; omega)
      exact le_of_lt hlt
  have hex : ∀ m, m < e → ∃ j, d - e ≤ j ∧ j < d ∧ posOf S u (a + j) = Dk m := by
    intro m hm
    have hmem := hemb_mem ⟨m, hm⟩
    rw [bpFinset3, Finset.mem_image] at hmem
    obtain ⟨j, hj, hjj⟩ := hmem
    rw [Finset.mem_Ico] at hj
    refine ⟨j, hj.1, hj.2, ?_⟩
    rw [hDk_def m hm]
    exact hjj
  set jk : ℕ → ℕ := fun m => if h : m < e then Classical.choose (hex m h) else d - e with hjk_def
  have hjk_spec : ∀ m (h : m < e), d - e ≤ jk m ∧ jk m < d ∧ posOf S u (a + jk m) = Dk m := by
    intro m hm
    rw [hjk_def]
    simp only [hm, dif_pos]
    exact Classical.choose_spec (hex m hm)
  have hjk_ge : ∀ m, m < e → d - e ≤ jk m := fun m hm => (hjk_spec m hm).1
  have hjk_lt : ∀ m, m < e → jk m < d := fun m hm => (hjk_spec m hm).2.1
  have hjk_eq : ∀ m, m < e → posOf S u (a + jk m) = Dk m := fun m hm => (hjk_spec m hm).2.2
  have hjk_inj : ∀ m₁ m₂, m₁ < e → m₂ < e → jk m₁ = jk m₂ → m₁ = m₂ := by
    intro m₁ m₂ h1 h2 heq
    have e1 : Dk m₁ = Dk m₂ := by
      rw [← hjk_eq m₁ h1, ← hjk_eq m₂ h2, heq]
    rw [hDk_def m₁ h1, hDk_def m₂ h2] at e1
    have hinjE := emb.injective e1
    exact congrArg Fin.val hinjE
  have hjk_surj : ∀ j, d - e ≤ j → j < d → ∃ m, m < e ∧ jk m = j := by
    intro j hj1 hj2
    have hmem : posOf S u (a + j) ∈ bpFinset3 S a u d e := by
      rw [bpFinset3]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, rfl⟩
    have hrange : Set.range (emb) = bpFinset3 S a u d e := Finset.range_orderEmbOfFin _ _
    obtain ⟨k, hk⟩ : ∃ k : Fin e, emb k = posOf S u (a + j) := by
      have hmem2 : posOf S u (a + j) ∈ Set.range emb := by
        rw [hrange]
        exact hmem
      obtain ⟨k', hk'⟩ := hmem2
      exact ⟨k', hk'⟩
    refine ⟨k.val, k.isLt, ?_⟩
    have heq1 : posOf S u (a + jk k.val) = Dk k.val := hjk_eq k.val k.isLt
    have heq2 : Dk k.val = posOf S u (a + j) := by
      rw [hDk_def k.val k.isLt]
      exact hk
    rw [heq2] at heq1
    exact hinj_bp (jk k.val) j
      (Finset.mem_Ico.mpr ⟨hjk_ge k.val k.isLt, hjk_lt k.val k.isLt⟩)
      (Finset.mem_Ico.mpr ⟨hj1, hj2⟩) heq1
  -- maximality: posOf (a+j) ≤ S-6 for j ∈ [d-e, d)
  have hpos_le : ∀ j, d - e ≤ j → j < d → posOf S u (a + j) ≤ S - 6 := by
    intro j hj1 hj2
    set t := j - (d - e) with ht_def
    have ht_e : t < e := by omega
    have e1 : a + j = 3 * d + t := by omega
    rw [e1]
    unfold posOf
    rw [← hM]
    -- ((3d+t)*u)%S = (S-6 + (t*u)%S)%S ≤ S-6 unless (t*u)%S ∈ [1,5]
    have hcast_t : ((t * u) % S : ZMod S) = (t : ZMod S) * u := by
      rw [ZMod.natCast_mod, Nat.cast_mul]
    by_cases ht0 : t = 0
    · rw [ht0, add_zero]
      have e3d : a + (d - e) = 3 * d := by omega
      rw [e3d]
      unfold posOf
      have e4 : 3 * d * u = (3 * d) * u := by ring
      rw [e4]
    · -- (t*u)%S ∉ [1,5]
      have hnot : ¬ (1 ≤ (t * u) % S ∧ (t * u) % S ≤ 5) := by
        intro hcon
        obtain ⟨hlo, hhi⟩ := hcon
        -- t ≡ ((t*u)%S) * a [MOD S]
        have hmodeq : t ≡ ((t * u) % S) * a [MOD S] := by
          have hua1 : (u : ZMod S) * a = 1 := ua_cast hua
          have hv : (((t * u) % S : ℕ) : ZMod S) * a = (t : ZMod S) := by
            rw [ZMod.natCast_mod, Nat.cast_mul]
            calc ((t : ZMod S) * u) * a = (t : ZMod S) * ((u : ZMod S) * a) := by ring
              _ = t := by rw [hua1, mul_one]
          have h2 := (ZMod.natCast_eq_natCast_iff' (((t * u) % S) * a) t S).mp (by
            calc (((t * u) % S * a : ℕ) : ZMod S)
                = (((t * u) % S : ℕ) : ZMod S) * a := by rw [Nat.cast_mul]
              _ = (t : ZMod S) := hv)
          exact h2.symm
        have h3 : t = (((t * u) % S) * a) % S := by
          have h4 : t % S = (((t * u) % S) * a) % S := hmodeq
          rw [Nat.mod_eq_of_lt (by omega : t < S)] at h4
          exact h4
        set s0 := (t * u) % S with hs0
        have hvals : s0 = 1 ∨ s0 = 2 ∨ s0 = 3 ∨ s0 = 4 ∨ s0 = 5 := by omega
        have ht_eq := h3
        rcases hvals with hs | hs | hs | hs | hs
        · rw [hs] at ht_eq
          have e1 : (1 * a) % S = a := by
            have h1 : 1 * a = a := by ring
            rw [h1]
            exact Nat.mod_eq_of_lt (by omega)
          rw [e1] at ht_eq; omega
        · rw [hs] at ht_eq
          have e1 : (2 * a) % S = 2 * a := Nat.mod_eq_of_lt (by omega)
          rw [e1] at ht_eq; omega
        · rw [hs] at ht_eq
          have e1 : (3 * a) % S = d + e := by
            have e2 : 3 * a = (d + e) + S := by omega
            rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [e1] at ht_eq; omega
        · rw [hs] at ht_eq
          have e1 : (4 * a) % S = 3 * d + 2 * e := by
            have e2 : 4 * a = (3 * d + 2 * e) + S := by omega
            rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [e1] at ht_eq; omega
        · rw [hs] at ht_eq
          have e1 : (5 * a) % S = e := by
            have e2 : 5 * a = e + 2 * S := by omega
            rw [e2, show e + 2 * S = e + S + S from by ring, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [e1] at ht_eq; omega
      -- now compute ((3d+t)*u)%S
      have hdecomp : (3 * d + t) * u = 3 * (d * u) + t * u := by ring
      rw [hdecomp, Nat.add_mod]
      have h3du : (3 * (d * u)) % S = S - 6 := by
        have h5 : ((3 * (d * u)) % S : ZMod S) = ((S - 6 : ℕ) : ZMod S) := by
          have e2 : ((3 : ℕ) : ZMod S) * (d : ZMod S) * u = 3 * ((d : ZMod S) * u) := by ring
          have hcast3 : (((3 * (d * u)) % S : ℕ) : ZMod S) =
              ((3 : ℕ) : ZMod S) * (d : ZMod S) * u := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
            ring
          rw [hcast3, e2, hdu_cast]
          have e1 : ((S - 6 : ℕ) : ZMod S) = -6 := by
            have hS6 : 6 ≤ S := by omega
            rw [Nat.cast_sub hS6]
            simp
          rw [e1]
          norm_num
        exact cast_eq_of_lt (Nat.mod_lt _ hSpos) (by omega) h5
      rw [h3du]
      by_cases hle : (t * u) % S ≤ 5
      · have h0 : (t * u) % S = 0 := by
          by_contra hc
          exact hnot ⟨by omega, hle⟩
        rw [h0, add_zero, Nat.mod_eq_of_lt (by omega : S - 6 < S), hM]
      · have hw : (t * u) % S + (S - 6) ≥ S := by omega
        have hw2 : (t * u) % S + (S - 6) < 2 * S := by
          have := Nat.mod_lt (t * u) hSpos
          omega
        have e1 : ((S - 6) + (t * u) % S) % S = (S - 6) + (t * u) % S - S := by
          have e2 : (S - 6) + (t * u) % S = ((S - 6) + (t * u) % S - S) + S := by omega
          conv_lhs => rw [e2]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1, hM]
        have hmlt : (t * u) % S < S := Nat.mod_lt _ hSpos
        omega
  have hjk_last : jk (e - 1) = d - e := by
    have hcard : (bpFinset3 S a u d e).card = e := by
      rw [bpFinset3, Finset.card_image_of_injOn, Nat.card_Ico]
      · omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
        exact hinj_bp x y (Finset.mem_Ico.mpr hx) (Finset.mem_Ico.mpr hy) hxy
    have hmax : emb ⟨e - 1, by omega⟩ =
        (bpFinset3 S a u d e).max' (Finset.card_pos.mp (by omega)) := by
      have h := Finset.orderEmbOfFin_last (s := bpFinset3 S a u d e) (k := e) hcard (by omega)
      exact h
    have hge : posOf S u (a + (d - e)) ≤ emb ⟨e - 1, by omega⟩ := by
      rw [hmax]
      apply Finset.le_max'
      rw [bpFinset3]
      exact Finset.mem_image.mpr ⟨d - e, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have heq1 : emb ⟨e - 1, by omega⟩ = posOf S u (a + jk (e - 1)) := by
      have h := hjk_eq (e - 1) (by omega)
      rw [hDk_def (e - 1) (by omega)] at h
      exact h.symm
    have hle2 : posOf S u (a + jk (e - 1)) ≤ S - 6 :=
      hpos_le (jk (e - 1)) (hjk_ge (e - 1) (by omega)) (hjk_lt (e - 1) (by omega))
    have hge2 : S - 6 ≤ posOf S u (a + jk (e - 1)) := by
      have h1 : S - 6 ≤ emb ⟨e - 1, by omega⟩ := by
        rw [← hM]
        exact hge
      rw [heq1] at h1
      exact h1
    have heqf : posOf S u (a + jk (e - 1)) = posOf S u (a + (d - e)) := by
      rw [hM]
      omega
    exact hinj_bp (jk (e - 1)) (d - e)
      (Finset.mem_Ico.mpr ⟨hjk_ge (e - 1) (by omega), hjk_lt (e - 1) (by omega)⟩)
      (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) heqf
  -- helper: ZMod cast for explicit offset identities
  have hcast_a : (a : ZMod S) = 2 * d + e := by
    have h := congrArg (fun x : ℕ => (x : ZMod S)) ha_eq
    push_cast at h
    exact h
  have hS_cast : (S : ZMod S) = 5 * d + 2 * e := by
    have h := congrArg (fun x : ℕ => (x : ZMod S)) hSeq
    push_cast at h
    exact h
  -- omegaOf at posOf x + k for explicit k, x: value y given by cast identity
  have hoff_add : ∀ (x k y : ℕ), x < S → y < S →
      (y : ZMod S) = (x : ZMod S) + k * (a : ZMod S) →
      omegaOf S a (posOf S u x + k) = y := by
    intro x k y hx hy hc
    have hmod : x + k * a ≡ y [MOD S] := by
      have hcast : ((x + k * a : ℕ) : ZMod S) = (y : ZMod S) := by
        rw [Nat.cast_add, Nat.cast_mul]
        exact hc.symm
      exact (ZMod.natCast_eq_natCast_iff' (x + k * a) y S).mp hcast
    exact omegaOf_at_pos_add_eq hSpos hua hx hy hmod
  have hoff_sub : ∀ (x i y : ℕ), x < S → y < S → i ≤ posOf S u x + S →
      (y : ZMod S) = (x : ZMod S) - i * (a : ZMod S) →
      omegaOf S a (posOf S u x + S - i) = y := by
    intro x i y hx hy hi hc
    exact omegaOf_posOf_add_S_sub_eq hSpos hua hi hy hc
  -- tour list definition
  set tourVals : List ℕ :=
    segW S a Dk e ++
    (List.range (e - 1)).flatMap (fun m => segR S a u (jk m) ++ segG S a Dk m) ++
    seg1class4 S a u d e ++
    (List.range (d - 1)).flatMap (fun s => blockMain S a u b d e (JF d e s)) ++
    blockChar S a u b d e with htour
  -- segment chain lemmas
  have hS_eq : S = a + b := rfl
  have hsegW_chain : (segW S a Dk e).IsChain (valRel2 a b) := by
    unfold segW
    exact posSeg_chain hSpos hS_eq
  have hsegG_chain : ∀ m, (segG S a Dk m).IsChain (valRel2 a b) := by
    intro m
    unfold segG
    exact posSeg_chain hSpos hS_eq
  have hsegR_chain : ∀ j, (segR S a u j).IsChain (valRel2 a b) := by
    intro j
    unfold segR
    exact posSeg_chain hSpos hS_eq
  have hseg1class4_chain : (seg1class4 S a u d e).IsChain (valRel2 a b) := by
    unfold seg1class4
    exact posSegB_chain hSpos hS_eq (by omega)
  have hsegA3_chain : ∀ J, (segA3 S a u d e J).IsChain (valRel2 a b) := by
    intro J
    unfold segA3
    apply posSegB_chain hSpos hS_eq
    by_cases hJ : J < d - e <;> simp [hJ] <;> omega
  have hsegPair3_chain : ∀ J, (segPair3 S a u b J).IsChain (valRel2 a b) := by
    intro J
    unfold segPair3
    exact posSeg_chain hSpos hS_eq
  have hseg1main_chain : ∀ J, (seg1main S a u b d e J).IsChain (valRel2 a b) := by
    intro J
    unfold seg1main
    by_cases hJ : J < d - e + 1
    · rw [if_pos hJ]
      exact posSegB_chain hSpos hS_eq (by omega)
    · rw [if_neg hJ]
      exact posSegB_chain hSpos hS_eq (by omega)
  have hseg1class2_chain : (seg1class2 S a u d e).IsChain (valRel2 a b) := by
    unfold seg1class2
    exact posSeg_chain hSpos hS_eq
  -- head/last values of segments
  have hDk0_pos : ∀ m, m < e → omegaOf S a (Dk m) = a + jk m := by
    intro m hm
    have h1 : Dk m = posOf S u (a + jk m) := (hjk_eq m hm).symm
    rw [h1]
    exact omegaOf_posOf_eq hSpos hua (hltS (jk m) (hjk_lt m hm))
  have hgap_pos : ∀ m, m + 1 < e → 0 < Dk (m + 1) - Dk m := by
    intro m hm
    have hlt : Dk m < Dk (m + 1) := by
      have h1 : m < e := by omega
      have h2 : emb ⟨m, h1⟩ < emb ⟨m + 1, hm⟩ :=
        emb.strictMono (show (⟨m, h1⟩ : Fin e) < ⟨m + 1, hm⟩ by
          rw [Fin.lt_def]; simp)
      rwa [hDk_def m h1, hDk_def (m + 1) hm]
    omega
  have hW_len_pos : 0 < Dk 0 + S - Dk (e - 1) := by
    have h1 : Dk (e - 1) < S := hDk_lt (e - 1) (by omega)
    have h2 : 0 < e := by omega
    omega
  have hsegW_last : (segW S a Dk e).getLast? =
      some (omegaOf S a (Dk 0 + S)) := by
    unfold segW
    rw [posSeg_getLast hW_len_pos]
    have h1 : Dk (e - 1) + 1 + (Dk 0 + S - Dk (e - 1) - 1) = Dk 0 + S := by
      have := hDk_lt (e - 1) (by omega)
      omega
    rw [h1]
    simp
  have hsegG_last : ∀ m, m + 1 < e →
      (segG S a Dk m).getLast? = some (omegaOf S a (Dk (m + 1))) := by
    intro m hm
    unfold segG
    rw [posSeg_getLast (hgap_pos m hm)]
    have h1 : Dk m + 1 + (Dk (m + 1) - Dk m - 1) = Dk (m + 1) := by
      have hle : Dk m < Dk (m + 1) := by
        have := hgap_pos m hm
        omega
      omega
    rw [h1]
    simp
  have hsegG_head : ∀ m, m + 1 < e →
      (segG S a Dk m).head? = some (omegaOf S a (Dk m + 1)) := by
    intro m hm
    unfold segG
    simpa using posSeg_head (S := S) (a := a) (r := 0) (start := Dk m + 1)
      (len := Dk (m + 1) - Dk m) (hgap_pos m hm)
  have hsegW_head : (segW S a Dk e).head? = some (omegaOf S a (Dk (e - 1) + 1)) := by
    unfold segW
    simpa using posSeg_head (S := S) (a := a) (r := 0) (start := Dk (e - 1) + 1)
      (len := Dk 0 + S - Dk (e - 1)) hW_len_pos
  -- tail values
  have hsegR_head : ∀ j, j < S → (segR S a u j).head? = some (S + j) := by
    intro j hj
    unfold segR
    rw [posSeg_head (by omega : 0 < 4)]
    simp [omegaOf_posOf_eq hSpos hua hj]
  have hsegR_last : ∀ j, j < d → (segR S a u j).getLast? = some (S + (d + e + j)) := by
    intro j hj
    unfold segR
    rw [posSeg_getLast (by omega : 0 < 4)]
    have h1 : posOf S u j + (4 - 1) = posOf S u j + 3 := by ring_nf
    rw [h1]
    have h2 : omegaOf S a (posOf S u j + 3) = d + e + j := by
      apply hoff_add j 3 (d + e + j) (by omega) (by omega)
      rw [hcast_a]
      have hSc : (S : ZMod S) = 5 * d + 2 * e := hS_cast
      have h0 : (5 : ZMod S) * d + 2 * e = 0 := by
        have := cast_id hSeq
        exact this
      push_cast
      have e3 : (d : ZMod S) + e + j =
          (j : ZMod S) + 3 * (2 * (d : ZMod S) + e) - ((5 : ZMod S) * d + 2 * e) := by ring
      rw [e3, h0]
      simp
    rw [h2]
    simp
  have hcast5 : (5 : ZMod S) * d + 2 * e = 0 := cast_id hSeq
  have hb3_cast : (b : ZMod S) = 3 * d + e := by
    have h := congrArg (fun x : ℕ => (x : ZMod S)) hb_eq
    push_cast at h
    rw [hcast_a] at h
    calc (b : ZMod S) = (2 * (d : ZMod S) + e) + d := h
      _ = 3 * d + e := by ring
  have hseg1class4_head : (seg1class4 S a u d e).head? = some (S + (d - e)) := by
    unfold seg1class4
    rw [posSegB_head (by omega : 0 < 4)]
    have h1 : omegaOf S a (posOf S u (d - e) + S) = d - e := by
      have h2 : ((d - e : ℕ) : ZMod S) = ((d - e : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by
        simp
      have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := d - e) (i := 0)
        (y := d - e) hSpos hua (by omega) (by omega) h2
      simpa using h3
    rw [h1]
    simp
  have hseg1class4_last : (seg1class4 S a u d e).getLast? = some (S + (S - 2 * e)) := by
    unfold seg1class4
    rw [posSegB_getLast (by omega : 0 < 4)]
    have h1 : omegaOf S a (posOf S u (d - e) + S - (4 - 1)) = S - 2 * e := by
      have hcast : ((S - 2 * e : ℕ) : ZMod S) =
          ((d - e : ℕ) : ZMod S) - (3 : ZMod S) * (a : ZMod S) := by
        rw [hcast_a]
        have hSle : 2 * e ≤ S := by omega
        have hde : e ≤ d := by omega
        have e2 : ((S - 2 * e : ℕ) : ZMod S) =
            ((d - e : ℕ) : ZMod S) - 3 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e) := by
          rw [Nat.cast_sub hSle, Nat.cast_sub hde]
          push_cast
          have e5 : ((d : ZMod S) - e) - 3 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e) =
              (5 : ZMod S) * d := by
            have h5d : (5 : ZMod S) * d = -2 * e := by
              have := hcast5
              calc (5 : ZMod S) * d = (5 : ZMod S) * d + 2 * e - 2 * e := by ring
                _ = -2 * e := by rw [this]; simp
            have e7 : ((d : ZMod S) - e) - 3 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e) =
                -2 * e := by ring
            rw [e7, ← h5d]
          rw [e5]
          have e6 : ((S : ZMod S)) - 2 * (e : ZMod S) = (5 : ZMod S) * d := by
            rw [hS_cast]
            ring
          rw [e6]
        rw [e2, hcast5]
        simp
      have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := d - e) (i := 3)
        (y := S - 2 * e) hSpos hua (by omega) (by omega) hcast
      have e4 : (4 - 1 : ℕ) = 3 := rfl
      rw [e4]
      exact h3
    rw [h1]
    simp
  -- A segment head/last
  have hsegA3_head : ∀ J, J < d →
      (segA3 S a u d e J).head? = some (2 * S + kjOf d e J) := by
    intro J hJ
    unfold segA3
    rw [posSegB_head (by by_cases hc : J < d - e <;> simp [hc] <;> omega)]
    have h1 : omegaOf S a (posOf S u (kjOf d e J) + S) = kjOf d e J := by
      have hkjS : kjOf d e J < S := by
        have := kjOf_lt hJ he1 (le_of_lt hed)
        omega
      have h2 : ((kjOf d e J : ℕ) : ZMod S) =
          ((kjOf d e J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
      have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := kjOf d e J) (i := 0)
        (y := kjOf d e J) hSpos hua (by omega) hkjS h2
      simpa using h3
    rw [h1]
  have hsegA3_last : ∀ J, J < d →
      (segA3 S a u d e J).getLast? = some (2 * S + (a + J)) := by
    intro J hJ
    unfold segA3
    by_cases hJc : J < d - e
    · rw [if_pos hJc, posSegB_getLast (by omega : 0 < 3)]
      have hkj : kjOf d e J = d + e + J := by unfold kjOf; rw [if_pos hJc]
      have h1 : omegaOf S a (posOf S u (kjOf d e J) + S - (3 - 1)) = a + J := by
        apply hoff_sub (kjOf d e J) 2 (a + J) (by
          have := kjOf_lt hJ he1 (le_of_lt hed); omega) (by omega) (by omega)
        rw [hkj, hcast_a]
        have hSle : a + J ≤ S := by omega
        have e2 : ((a + J : ℕ) : ZMod S) =
            ((d + e + J : ℕ) : ZMod S) - 2 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e) := by
          rw [Nat.cast_add, hcast_a]
          push_cast
          ring
        rw [e2, hcast5]
        simp
      have e3 : (3 - 1 : ℕ) = 2 := rfl
      rw [e3, h1]
    · rw [if_neg hJc, posSegB_getLast (by omega : 0 < 5)]
      have hkj : kjOf d e J = e + J := by unfold kjOf; rw [if_neg hJc]
      have h1 : omegaOf S a (posOf S u (kjOf d e J) + S - (5 - 1)) = a + J := by
        apply hoff_sub (kjOf d e J) 4 (a + J) (by
          have := kjOf_lt hJ he1 (le_of_lt hed); omega) (by omega) (by omega)
        rw [hkj, hcast_a]
        have e2 : ((a + J : ℕ) : ZMod S) =
            ((e + J : ℕ) : ZMod S) - 4 * (2 * (d : ZMod S) + e) + 2 * ((5 : ZMod S) * d + 2 * e) := by
          rw [Nat.cast_add, hcast_a]
          push_cast
          ring
        rw [e2, hcast5]
        simp only [Nat.cast_ofNat, mul_zero, add_zero]
      have e3 : (5 - 1 : ℕ) = 4 := rfl
      rw [e3, h1]
  have hsegPair3_head : ∀ J, J < d →
      (segPair3 S a u b J).head? = some (2 * S + (b + J)) := by
    intro J hJ
    unfold segPair3
    rw [posSeg_head (by omega : 0 < 2)]
    have h1 : omegaOf S a (posOf S u (b + J)) = b + J :=
      omegaOf_posOf_eq hSpos hua (by omega)
    rw [h1]
  have hsegPair3_last : ∀ J, J < d →
      (segPair3 S a u b J).getLast? = some (2 * S + J) := by
    intro J hJ
    unfold segPair3
    rw [posSeg_getLast (by omega : 0 < 2)]
    have h1 : omegaOf S a (posOf S u (b + J) + (2 - 1)) = J := by
      apply hoff_add (b + J) 1 J (by omega) (by omega)
      rw [hcast_a]
      push_cast
      have e2 : ((b + J : ℕ) : ZMod S) + 1 * (2 * (d : ZMod S) + e) =
          (J : ZMod S) + ((5 : ZMod S) * d + 2 * e) := by
        have hb_cast : (b : ZMod S) = 3 * d + e := by
          have h := congrArg (fun x : ℕ => (x : ZMod S)) hb_eq
          push_cast at h
          rw [hcast_a] at h
          calc (b : ZMod S) = (2 * (d : ZMod S) + e) + d := h
            _ = 3 * d + e := by ring
        rw [Nat.cast_add, hb_cast]
        push_cast
        ring
      have e5 : (J : ZMod S) = (b : ZMod S) + J + 1 * (2 * (d : ZMod S) + e) := by
        rw [Nat.cast_add] at e2
        calc (J : ZMod S) = (J : ZMod S) + ((5 : ZMod S) * d + 2 * e) := by rw [hcast5]; simp
          _ = (b : ZMod S) + J + 1 * (2 * (d : ZMod S) + e) := e2.symm
      exact e5
    have e4 : (2 - 1 : ℕ) = 1 := rfl
    rw [e4, h1]
  have hseg1main_head : ∀ J, J < d →
      (seg1main S a u b d e J).head? =
        some (if J < d - e + 1 then S + (a + J) else S + (b + J)) := by
    intro J hJ
    unfold seg1main
    by_cases hJc : J < d - e + 1
    · rw [if_pos hJc, if_pos hJc, posSegB_head (by omega : 0 < 5)]
      have h1 : omegaOf S a (posOf S u (a + J) + S) = a + J := by
        have h2 : ((a + J : ℕ) : ZMod S) =
            ((a + J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := a + J) (i := 0)
          (y := a + J) hSpos hua (by omega) (by omega) h2
        simpa using h3
      rw [h1]
      simp
    · rw [if_neg hJc, if_neg hJc, posSegB_head (by omega : 0 < 3)]
      have h1 : omegaOf S a (posOf S u (b + J) + S) = b + J := by
        have h2 : ((b + J : ℕ) : ZMod S) =
            ((b + J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := b + J) (i := 0)
          (y := b + J) hSpos hua (by omega) (by omega) h2
        simpa using h3
      rw [h1]
      simp
  have hseg1main_last : ∀ J, J < d →
      (seg1main S a u b d e J).getLast? = some (S + (J + 4 * d + e)) := by
    intro J hJ
    unfold seg1main
    by_cases hJc : J < d - e + 1
    · rw [if_pos hJc, posSegB_getLast (by omega : 0 < 5)]
      have h1 : omegaOf S a (posOf S u (a + J) + S - (5 - 1)) = J + 4 * d + e := by
        apply hoff_sub (a + J) 4 (J + 4 * d + e) (by omega) (by omega) (by omega)
        rw [hcast_a]
        have e2 : ((J + 4 * d + e : ℕ) : ZMod S) =
            ((a + J : ℕ) : ZMod S) - 4 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [hcast_a]
          have h5d : (4 : ZMod S) * d + e = -(d + e) := by
            calc (4 : ZMod S) * d + e = (5 : ZMod S) * d + 2 * e + (-(d + e)) := by ring
              _ = -(d + e) := by rw [hcast5]; simp
          calc (J : ZMod S) + 4 * d + e = (J : ZMod S) + (4 * d + e) := by ring
            _ = (J : ZMod S) + (-(d + e)) := by rw [h5d]
            _ = (2 * (d : ZMod S) + e) + J - 4 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e) := by
                have h5 := hcast5
                calc (J : ZMod S) + (-(d + e)) = (J : ZMod S) + ((5 : ZMod S) * d + 2 * e) + (-(d + e)) := by
                      rw [h5]; simp
                  _ = (2 * (d : ZMod S) + e) + J - 4 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e) := by
                      have hdiff : (J : ZMod S) + ((5 : ZMod S) * d + 2 * e) + (-(d + e)) =
                          ((2 * (d : ZMod S) + e) + J - 4 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e)) +
                            ((5 : ZMod S) * d + 2 * e) := by ring
                      rw [hdiff, hcast5]
                      simp
        rw [e2, hcast5]
        simp only [Nat.cast_ofNat, add_zero, mul_zero]
      have e3 : (5 - 1 : ℕ) = 4 := rfl
      rw [e3, h1]
      simp
    · rw [if_neg hJc, posSegB_getLast (by omega : 0 < 3)]
      have h1 : omegaOf S a (posOf S u (b + J) + S - (3 - 1)) = J + 4 * d + e := by
        apply hoff_sub (b + J) 2 (J + 4 * d + e) (by omega) (by omega) (by omega)
        rw [hcast_a]
        have hb_cast : (b : ZMod S) = 3 * d + e := by
          have h := congrArg (fun x : ℕ => (x : ZMod S)) hb_eq
          push_cast at h
          rw [hcast_a] at h
          calc (b : ZMod S) = (2 * (d : ZMod S) + e) + d := h
            _ = 3 * d + e := by ring
        have e2 : ((J + 4 * d + e : ℕ) : ZMod S) =
            ((b + J : ℕ) : ZMod S) - 2 * (2 * (d : ZMod S) + e) + ((5 : ZMod S) * d + 2 * e) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [hb_cast]
          ring
        rw [e2, hcast5]
        simp
      have e3 : (3 - 1 : ℕ) = 2 := rfl
      rw [e3, h1]
      simp
  have hseg1class2_head : (seg1class2 S a u d e).head? = some (S + 3 * d) := by
    unfold seg1class2
    rw [posSeg_head (by omega : 0 < 3)]
    have h1 : omegaOf S a (posOf S u (a + (d - e))) = a + (d - e) :=
      omegaOf_posOf_eq hSpos hua (by omega)
    rw [h1]
    have e1 : a + (d - e) = 3 * d := by omega
    rw [e1]
    simp
  have hseg1class2_last : (seg1class2 S a u d e).getLast? = some (S + 2 * d) := by
    unfold seg1class2
    rw [posSeg_getLast (by omega : 0 < 3)]
    have h1 : omegaOf S a (posOf S u (a + (d - e)) + (3 - 1)) = 2 * d := by
      apply hoff_add (a + (d - e)) 2 (2 * d) (by omega) (by omega)
      rw [hcast_a]
      have e2 : ((2 * d : ℕ) : ZMod S) =
          ((a + (d - e) : ℕ) : ZMod S) + 2 * (2 * (d : ZMod S) + e) - ((5 : ZMod S) * d + 2 * e) := by
        have hde : e ≤ d := by omega
        have hcast_sub : ((d - e : ℕ) : ZMod S) = (d : ZMod S) - e := by
          exact_mod_cast Nat.cast_sub hde
        rw [Nat.cast_add, hcast_sub, hcast_a]
        push_cast
        ring
      rw [e2, hcast5]
      simp only [Nat.cast_ofNat, sub_zero]
    have e3 : (3 - 1 : ℕ) = 2 := rfl
    rw [e3, h1]
    simp
  -- junctions
  have hjW_R0 : ∀ x ∈ (segW S a Dk e).getLast?, ∀ y ∈ (segR S a u (jk 0)).head?,
      valRel2 a b x y := by
    intro x hx y hy
    rw [hsegW_last] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hsegR_head (jk 0) (by have := hjk_lt 0 (by omega); omega)] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    rw [omegaOf_add_S, hDk0_pos 0 (by omega)]
    unfold valRel2
    right; right; left
    omega
  have hjR_G : ∀ m, m < e - 1 →
      ∀ x ∈ (segR S a u (jk m)).getLast?, ∀ y ∈ (segG S a Dk m).head?,
        valRel2 a b x y := by
    intro m hm x hx y hy
    have hm1 : m + 1 < e := by omega
    rw [hsegR_last (jk m) (hjk_lt m (by omega))] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hsegG_head m hm1] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    have hval : omegaOf S a (Dk m + 1) = 2 * a + jk m := by
      have h1 : Dk m = posOf S u (a + jk m) := (hjk_eq m (by omega)).symm
      rw [h1]
      have hjkmd : jk m < d := hjk_lt m (by omega)
      apply hoff_add (a + jk m) 1 (2 * a + jk m) (hltS (jk m) hjkmd) (by omega)
      have e2 : ((2 * a + jk m : ℕ) : ZMod S) =
          ((a + jk m : ℕ) : ZMod S) + 1 * (a : ZMod S) := by
        simp only [Nat.cast_add, Nat.cast_mul]
        push_cast
        ring
      have e3 : (a : ZMod S) = 2 * (d : ZMod S) + e := hcast_a
      calc ((2 * a + jk m : ℕ) : ZMod S) = ((a + jk m : ℕ) : ZMod S) + 1 * (a : ZMod S) := e2
        _ = ((a + jk m : ℕ) : ZMod S) + ((1 : ℕ) : ZMod S) * (a : ZMod S) := by
            simp
    rw [hval]
    unfold valRel2
    right; left
    omega
  have hjG_R : ∀ m, m < e - 1 →
      ∀ x ∈ (segG S a Dk m).getLast?, ∀ y ∈ (segR S a u (jk (m + 1))).head?,
        valRel2 a b x y := by
    intro m hm x hx y hy
    have hm1 : m + 1 < e := by omega
    rw [hsegG_last m hm1, hDk0_pos (m + 1) hm1] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hsegR_head (jk (m + 1)) (by have := hjk_lt (m + 1) hm1; omega)] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    unfold valRel2
    right; right; left
    omega
  have hjW_c4 : ∀ x ∈ (segW S a Dk e).getLast?,
      ∀ y ∈ (seg1class4 S a u d e).head?, e = 1 → valRel2 a b x y := by
    intro x hx y hy he1'
    rw [hsegW_last] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hseg1class4_head] at hy
    simp only [Option.mem_some_iff] at hy
    have hjk0 : jk 0 = d - e := by
      have h := hjk_last
      have e2 : e - 1 = 0 := by omega
      rw [e2] at h
      exact h
    rw [omegaOf_add_S, hDk0_pos 0 (by omega), hjk0]
    have e3 : a + (d - e) = 3 * d := by omega
    rw [e3]
    unfold valRel2
    right; right; left
    omega
  have hjG_c4 : ∀ m, m + 1 = e - 1 →
      ∀ x ∈ (segG S a Dk m).getLast?,
      ∀ y ∈ (seg1class4 S a u d e).head?, valRel2 a b x y := by
    intro m hm x hx y hy
    have hm1 : m + 1 < e := by omega
    have hjkm : jk (m + 1) = d - e := by rw [hm]; exact hjk_last
    rw [hsegG_last m hm1, hDk0_pos (m + 1) hm1, hjkm] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hseg1class4_head] at hy
    simp only [Option.mem_some_iff] at hy
    have e1 : a + (d - e) = 3 * d := by omega
    rw [e1]
    unfold valRel2
    right; right; left
    omega
  have hjc4_A : ∀ x ∈ (seg1class4 S a u d e).getLast?,
      ∀ y ∈ (segA3 S a u d e (JF d e 0)).head?, valRel2 a b x y := by
    intro x hx y hy
    rw [hseg1class4_last] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    have hJ0 : JF d e 0 < d := JF_lt hdpos
    rw [hsegA3_head (JF d e 0) hJ0] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    have hkj0 : kjOf d e (JF d e 0) = 2 * d - e := by
      have h1 : JF d e 0 = stepOf d e (d - e) := by
        unfold JF jEntry
        rw [zero_mul, add_zero, Nat.mod_eq_of_lt (stepOf_lt hdpos)]
      rw [h1]
      have h2 := kjOf_stepOf (J := d - e) (by omega) hdpos he1 hed
      omega
    rw [hkj0]
    unfold valRel2
    left
    omega
  have hjA_p : ∀ J, J < d →
      ∀ x ∈ (segA3 S a u d e J).getLast?, ∀ y ∈ ([3 * S + J] : List ℕ).head?,
        valRel2 a b x y := by
    intro J hJ x hx y hy
    rw [hsegA3_last J hJ] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    subst hy
    unfold valRel2
    right; right; left
    omega
  have hjp_Pair : ∀ J, J < d →
      ∀ x ∈ ([3 * S + J] : List ℕ).getLast?, ∀ y ∈ (segPair3 S a u b J).head?,
        valRel2 a b x y := by
    intro J hJ x hx y hy
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
    subst hx
    rw [hsegPair3_head J hJ] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    unfold valRel2
    right; left
    omega
  have hjPair_seg1 : ∀ J, J < d →
      ∀ x ∈ (segPair3 S a u b J).getLast?, ∀ y ∈ (seg1main S a u b d e J).head?,
        valRel2 a b x y := by
    intro J hJ x hx y hy
    rw [hsegPair3_last J hJ] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hseg1main_head J hJ] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    by_cases hJc : J < d - e + 1
    · rw [if_pos hJc]
      unfold valRel2
      right; right; right
      omega
    · rw [if_neg hJc]
      unfold valRel2
      right; left
      omega
  have hjseg1_A : ∀ J, J < d → J ≠ d - e →
      ∀ x ∈ (seg1main S a u b d e J).getLast?,
      ∀ y ∈ (segA3 S a u d e (stepOf d e J)).head?, valRel2 a b x y := by
    intro J hJ hne x hx y hy
    rw [hseg1main_last J hJ] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    have hstep : stepOf d e J < d := stepOf_lt hdpos
    rw [hsegA3_head (stepOf d e J) hstep, kjOf_stepOf hJ hdpos he1 hed] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    unfold valRel2
    left
    omega
  have hjPair_c2 : ∀ x ∈ (segPair3 S a u b (d - e)).getLast?,
      ∀ y ∈ (seg1class2 S a u d e).head?, valRel2 a b x y := by
    intro x hx y hy
    rw [hsegPair3_last (d - e) (by omega)] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hseg1class2_head] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    unfold valRel2
    right; right; right
    omega
  have hjc2_W : ∀ x ∈ (seg1class2 S a u d e).getLast?,
      ∀ y ∈ (segW S a Dk e).head?, valRel2 a b x y := by
    intro x hx y hy
    rw [hseg1class2_last] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hsegW_head] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    have hval : omegaOf S a (Dk (e - 1) + 1) = 5 * d + e := by
      have h1 : Dk (e - 1) = posOf S u (a + jk (e - 1)) := (hjk_eq (e - 1) (by omega)).symm
      rw [h1, hjk_last]
      apply hoff_add (a + (d - e)) 1 (5 * d + e) (by omega) (by omega)
      have e2 : ((5 * d + e : ℕ) : ZMod S) =
          ((a + (d - e) : ℕ) : ZMod S) + 1 * (a : ZMod S) := by
        have hde : e ≤ d := by omega
        have hsub : ((d - e : ℕ) : ZMod S) = (d : ZMod S) - e := by
          exact_mod_cast Nat.cast_sub hde
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        rw [hsub, hcast_a]
        ring
      have e3 : (a : ZMod S) = 2 * (d : ZMod S) + e := hcast_a
      calc ((5 * d + e : ℕ) : ZMod S) = ((a + (d - e) : ℕ) : ZMod S) + 1 * (a : ZMod S) := e2
        _ = ((a + (d - e) : ℕ) : ZMod S) + ((1 : ℕ) : ZMod S) * (a : ZMod S) := by simp
    rw [hval]
    unfold valRel2
    right; left
    omega
  -- block chains
  have hblockMain_chain : ∀ J, J < d → (blockMain S a u b d e J).IsChain (valRel2 a b) := by
    intro J hJ
    have h1 : (segA3 S a u d e J).IsChain (valRel2 a b) := hsegA3_chain J
    have h2 : (segPair3 S a u b J).IsChain (valRel2 a b) := hsegPair3_chain J
    have h3 : (seg1main S a u b d e J).IsChain (valRel2 a b) := hseg1main_chain J
    have step1 : (segA3 S a u d e J ++ [3 * S + J]).IsChain (valRel2 a b) := by
      refine List.IsChain.append h1 (List.isChain_singleton _) ?_
      intro x hx y hy
      have hgl : (segA3 S a u d e J).getLast? = some (2 * S + (a + J)) := hsegA3_last J hJ
      rw [hgl] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      simp only [List.head?_singleton, Option.mem_some_iff] at hy
      subst hy
      exact hjA_p J hJ _ (by rw [hgl]; simp) _ (by simp)
    have step2 : ((segA3 S a u d e J ++ [3 * S + J]) ++ segPair3 S a u b J).IsChain (valRel2 a b) := by
      refine List.IsChain.append step1 h2 ?_
      intro x hx y hy
      have hgl : (segA3 S a u d e J ++ [3 * S + J]).getLast? = some (3 * S + J) := by
        rw [List.getLast?_append_of_ne_nil]
        · simp
        · simp
      rw [hgl] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      exact hjp_Pair J hJ _ (by rw [List.getLast?_singleton]; simp) _ hy
    have step3 : (((segA3 S a u d e J ++ [3 * S + J]) ++ segPair3 S a u b J) ++
        seg1main S a u b d e J).IsChain (valRel2 a b) := by
      refine List.IsChain.append step2 h3 ?_
      intro x hx y hy
      have hgl : ((segA3 S a u d e J ++ [3 * S + J]) ++ segPair3 S a u b J).getLast? =
          (segPair3 S a u b J).getLast? := by
        rw [List.getLast?_append_of_ne_nil]
        unfold segPair3
        simp [posSeg]
      rw [hgl, hsegPair3_last J hJ] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      exact hjPair_seg1 J hJ _ (by rw [hsegPair3_last J hJ]; simp) _ hy
    unfold blockMain
    exact step3
  have hblockChar_chain : (blockChar S a u b d e).IsChain (valRel2 a b) := by
    have hJ : d - e < d := by omega
    have h1 : (segA3 S a u d e (d - e)).IsChain (valRel2 a b) := hsegA3_chain (d - e)
    have h2 : (segPair3 S a u b (d - e)).IsChain (valRel2 a b) := hsegPair3_chain (d - e)
    have h3 : (seg1class2 S a u d e).IsChain (valRel2 a b) := hseg1class2_chain
    have step1 : (segA3 S a u d e (d - e) ++ [3 * S + (d - e)]).IsChain (valRel2 a b) := by
      refine List.IsChain.append h1 (List.isChain_singleton _) ?_
      intro x hx y hy
      have hgl : (segA3 S a u d e (d - e)).getLast? = some (2 * S + (a + (d - e))) :=
        hsegA3_last (d - e) hJ
      rw [hgl] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      simp only [List.head?_singleton, Option.mem_some_iff] at hy
      subst hy
      exact hjA_p (d - e) hJ _ (by rw [hgl]; simp) _ (by simp)
    have step2 : ((segA3 S a u d e (d - e) ++ [3 * S + (d - e)]) ++
        segPair3 S a u b (d - e)).IsChain (valRel2 a b) := by
      refine List.IsChain.append step1 h2 ?_
      intro x hx y hy
      have hgl : (segA3 S a u d e (d - e) ++ [3 * S + (d - e)]).getLast? =
          some (3 * S + (d - e)) := by
        rw [List.getLast?_append_of_ne_nil]
        · simp
        · simp
      rw [hgl] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      exact hjp_Pair (d - e) hJ _ (by rw [List.getLast?_singleton]; simp) _ hy
    have step3 : (((segA3 S a u d e (d - e) ++ [3 * S + (d - e)]) ++
        segPair3 S a u b (d - e)) ++ seg1class2 S a u d e).IsChain (valRel2 a b) := by
      refine List.IsChain.append step2 h3 ?_
      intro x hx y hy
      have hgl : ((segA3 S a u d e (d - e) ++ [3 * S + (d - e)]) ++
          segPair3 S a u b (d - e)).getLast? = (segPair3 S a u b (d - e)).getLast? := by
        rw [List.getLast?_append_of_ne_nil]
        unfold segPair3
        simp [posSeg]
      rw [hgl, hsegPair3_last (d - e) hJ] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      exact hjPair_c2 _ (by rw [hsegPair3_last (d - e) hJ]; simp) _ hy
    unfold blockChar
    exact step3
  -- flatMap chain for the row0/row1 chain phase
  have hchainphase_chain : ∀ m, m ≤ e - 1 →
      ((List.range m).flatMap (fun k => segR S a u (jk k) ++ segG S a Dk k)).IsChain
        (valRel2 a b) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ e - 1 := by omega
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      have hseg : (segR S a u (jk m) ++ segG S a Dk m).IsChain (valRel2 a b) := by
        refine List.IsChain.append (hsegR_chain (jk m)) (hsegG_chain m) ?_
        intro x hx y hy
        have hm1 : m + 1 < e := by omega
        exact hjR_G m (by omega) x hx y hy
      by_cases hm0 : m = 0
      · subst hm0
        simp only [List.range_zero, List.flatMap_nil, List.nil_append]
        exact hseg
      · refine List.IsChain.append (ih hm') hseg ?_
        intro x hx y hy
        have hgl : ((List.range m).flatMap
            (fun k => segR S a u (jk k) ++ segG S a Dk k)).getLast? =
            (segG S a Dk (m - 1)).getLast? := by
          have e1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [e1, List.range_succ, List.flatMap_append]
          simp only [List.flatMap_singleton]
          have hneG : segG S a Dk (m - 1) ≠ [] := by
            intro hempty
            have hmem : omegaOf S a (Dk (m - 1) + 1) ∈ segG S a Dk (m - 1) := by
              unfold segG
              rw [posSeg_mem]
              exact ⟨0, hgap_pos (m - 1) (by omega), by simp⟩
            rw [hempty] at hmem
            simp at hmem
          have hne2 : (segR S a u (jk (m - 1)) ++ segG S a Dk (m - 1)) ≠ [] := by
            intro hempty
            rw [List.append_eq_nil_iff] at hempty
            exact hneG hempty.2
          rw [List.getLast?_append_of_ne_nil _ hne2, List.getLast?_append_of_ne_nil _ hneG]
        rw [hgl] at hx
        have hjun := hjG_R (m - 1) (by omega)
        have e1 : m - 1 + 1 = m := by omega
        rw [e1] at hjun
        have hgl2 : (segR S a u (jk m) ++ segG S a Dk m).head? =
            (segR S a u (jk m)).head? := by
          rw [List.head?_append_of_ne_nil]
          intro hempty
          have hmem : S + jk m ∈ segR S a u (jk m) := by
            unfold segR
            rw [posSeg_mem]
            refine ⟨0, by omega, ?_⟩
            simp only [add_zero, one_mul]
            rw [omegaOf_posOf_eq hSpos hua (by
              have := hjk_lt m (by omega); omega)]
          rw [hempty] at hmem
          simp at hmem
        rw [hgl2] at hy
        exact hjun x hx y hy
  have hblockMain_ne : ∀ J, J < d → blockMain S a u b d e J ≠ [] := by
    intro J hJd hempty
    unfold blockMain at hempty
    have hmem : 2 * S + kjOf d e J ∈ blockMain S a u b d e J := by
      unfold blockMain segA3
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      rw [posSegB_mem]
      refine ⟨0, by by_cases hc : J < d - e <;> simp [hc] <;> omega, ?_⟩
      have hkjS : kjOf d e J < S := by
        have hlt : kjOf d e J < 2 * d := kjOf_lt hJd he1 (le_of_lt hed)
        omega
      have h2 : ((kjOf d e J : ℕ) : ZMod S) =
          ((kjOf d e J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
      have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := kjOf d e J) (i := 0)
        (y := kjOf d e J) hSpos hua (by omega) hkjS h2
      exact (congrArg (fun v => 2 * S + v) h3).symm
    unfold blockMain at hmem
    rw [hempty] at hmem
    simp at hmem
  have hblockMain_head : ∀ J, J < d →
      (blockMain S a u b d e J).head? = some (2 * S + kjOf d e J) := by
    intro J hJ
    unfold blockMain
    have hne : segA3 S a u d e J ≠ [] := by
      intro hempty
      have hmem : 2 * S + kjOf d e J ∈ segA3 S a u d e J := by
        unfold segA3
        rw [posSegB_mem]
        refine ⟨0, by by_cases hc : J < d - e <;> simp [hc] <;> omega, ?_⟩
        have hkjS : kjOf d e J < S := by
          have := kjOf_lt hJ he1 (le_of_lt hed)
          omega
        have h2 : ((kjOf d e J : ℕ) : ZMod S) =
            ((kjOf d e J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := kjOf d e J) (i := 0)
          (y := kjOf d e J) hSpos hua (by omega) hkjS h2
        exact (congrArg (fun v => 2 * S + v) h3).symm
      rw [hempty] at hmem
      simp at hmem
    have hne3 : (segA3 S a u d e J ++ [3 * S + J] ++ segPair3 S a u b J) ≠ [] := by
      intro hempty
      have hmem : 2 * S + kjOf d e J ∈ (segA3 S a u d e J ++ [3 * S + J] ++ segPair3 S a u b J) := by
        apply List.mem_append_left
        apply List.mem_append_left
        unfold segA3
        rw [posSegB_mem]
        refine ⟨0, by by_cases hc : J < d - e <;> simp [hc] <;> omega, ?_⟩
        have hkjS : kjOf d e J < S := by
          have hlt : kjOf d e J < 2 * d := kjOf_lt hJ he1 (le_of_lt hed)
          omega
        have h2 : ((kjOf d e J : ℕ) : ZMod S) =
            ((kjOf d e J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := kjOf d e J) (i := 0)
          (y := kjOf d e J) hSpos hua (by omega) hkjS h2
        exact (congrArg (fun v => 2 * S + v) h3).symm
      rw [hempty] at hmem
      simp at hmem
    have hne2 : (segA3 S a u d e J ++ [3 * S + J]) ≠ [] := by
      intro hempty2
      rw [List.append_eq_nil_iff] at hempty2
      exact hne hempty2.1
    rw [List.head?_append_of_ne_nil _ hne3, List.head?_append_of_ne_nil _ hne2,
      List.head?_append_of_ne_nil _ hne]
    exact hsegA3_head J hJ
  have hblockMain_last : ∀ J, J < d →
      (blockMain S a u b d e J).getLast? = some (S + (J + 4 * d + e)) := by
    intro J hJ
    unfold blockMain
    have hne : seg1main S a u b d e J ≠ [] := by
      intro hempty
      unfold seg1main at hempty
      by_cases hJc : J < d - e + 1
      · rw [if_pos hJc] at hempty
        simp [posSegB] at hempty
      · rw [if_neg hJc] at hempty
        simp [posSegB] at hempty
    rw [List.getLast?_append_of_ne_nil _ hne]
    exact hseg1main_last J hJ
  have hmain_chain : ∀ m, m ≤ d - 1 →
      ((List.range m).flatMap (fun s => blockMain S a u b d e (JF d e s))).IsChain
        (valRel2 a b) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ d - 1 := by omega
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      have hseg : (blockMain S a u b d e (JF d e m)).IsChain (valRel2 a b) :=
        hblockMain_chain (JF d e m) (JF_lt hdpos)
      by_cases hm0 : m = 0
      · subst hm0
        simp only [List.range_zero, List.flatMap_nil, List.nil_append]
        exact hseg
      · refine List.IsChain.append (ih hm') hseg ?_
        intro x hx y hy
        have hgl : ((List.range m).flatMap
            (fun s => blockMain S a u b d e (JF d e s))).getLast? =
            (blockMain S a u b d e (JF d e (m - 1))).getLast? := by
          have e1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [e1, List.range_succ, List.flatMap_append]
          simp only [List.flatMap_singleton]
          exact List.getLast?_append_of_ne_nil _ (hblockMain_ne (JF d e (m - 1)) (JF_lt hdpos))
        rw [hgl, hblockMain_last (JF d e (m - 1)) (JF_lt hdpos)] at hx
        simp only [Option.mem_some_iff] at hx
        subst hx
        have hgl2 : (blockMain S a u b d e (JF d e m)).head? =
            some (2 * S + kjOf d e (JF d e m)) :=
          hblockMain_head (JF d e m) (JF_lt hdpos)
        rw [hgl2] at hy
        simp only [Option.mem_some_iff] at hy
        subst hy
        have hstep : JF d e m = stepOf d e (JF d e (m - 1)) := by
          have h := JF_succ (d := d) (e := e) (s := m - 1)
          have e1 : m - 1 + 1 = m := by omega
          rw [e1] at h
          exact h
        rw [hstep, kjOf_stepOf (JF_lt hdpos) hdpos he1 hed]
        unfold valRel2
        left
        omega
  have hblockChar_last : (blockChar S a u b d e).getLast? = some (S + 2 * d) := by
    unfold blockChar
    have hne : seg1class2 S a u d e ≠ [] := by
      intro hempty
      unfold seg1class2 at hempty
      simp [posSeg] at hempty
    rw [List.getLast?_append_of_ne_nil _ hne]
    exact hseg1class2_last
  have hblockChar_head : (blockChar S a u b d e).head? =
      some (2 * S + kjOf d e (d - e)) := by
    unfold blockChar
    have hneA : segA3 S a u d e (d - e) ≠ [] := by
      intro hempty
      have hmem : 2 * S + kjOf d e (d - e) ∈ segA3 S a u d e (d - e) := by
        unfold segA3
        rw [posSegB_mem]
        refine ⟨0, by simp, ?_⟩
        have hkjS : kjOf d e (d - e) < S := by
          have hlt : kjOf d e (d - e) < 2 * d := kjOf_lt (by omega) he1 (le_of_lt hed)
          omega
        have h2 : ((kjOf d e (d - e) : ℕ) : ZMod S) =
            ((kjOf d e (d - e) : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := kjOf d e (d - e)) (i := 0)
          (y := kjOf d e (d - e)) hSpos hua (by omega) hkjS h2
        exact (congrArg (fun v => 2 * S + v) h3).symm
      rw [hempty] at hmem
      simp at hmem
    have hne2 : (segA3 S a u d e (d - e) ++ [3 * S + (d - e)]) ≠ [] := by
      intro hempty
      rw [List.append_eq_nil_iff] at hempty
      exact hneA hempty.1
    have hne3 : (segA3 S a u d e (d - e) ++ [3 * S + (d - e)] ++ segPair3 S a u b (d - e)) ≠ [] := by
      intro hempty
      rw [List.append_eq_nil_iff] at hempty
      exact hne2 hempty.1
    rw [List.head?_append_of_ne_nil _ hne3, List.head?_append_of_ne_nil _ hne2,
      List.head?_append_of_ne_nil _ hneA]
    exact hsegA3_head (d - e) (by omega)
  -- overall chain by appending pieces
  have hsegW_ne : segW S a Dk e ≠ [] := by
    intro hempty
    have hmem : omegaOf S a (Dk (e - 1) + 1) ∈ segW S a Dk e := by
      unfold segW
      rw [posSeg_mem]
      exact ⟨0, hW_len_pos, by simp⟩
    rw [hempty] at hmem
    simp at hmem
  have hphase_ne : ∀ m, m ≤ e - 1 → m > 0 →
      ((List.range m).flatMap (fun k => segR S a u (jk k) ++ segG S a Dk k)) ≠ [] := by
    intro m hm hmpos hempty
    have hmem : S + jk 0 ∈ (segR S a u (jk 0) ++ segG S a Dk 0) := by
      apply List.mem_append_left
      unfold segR
      rw [posSeg_mem]
      refine ⟨0, by omega, ?_⟩
      simp only [add_zero, one_mul]
      rw [omegaOf_posOf_eq hSpos hua (by have := hjk_lt 0 (by omega); omega)]
    have hmem2 : S + jk 0 ∈ (List.range m).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k) :=
      List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hmpos, hmem⟩
    rw [hempty] at hmem2
    simp at hmem2
  have hmain_ne : ∀ m, m ≤ d - 1 → m > 0 →
      ((List.range m).flatMap (fun s => blockMain S a u b d e (JF d e s))) ≠ [] := by
    intro m hm hmpos hempty
    have hmem : 2 * S + kjOf d e (JF d e 0) ∈ blockMain S a u b d e (JF d e 0) := by
      have h1 : (blockMain S a u b d e (JF d e 0)).head? =
          some (2 * S + kjOf d e (JF d e 0)) := hblockMain_head (JF d e 0) (JF_lt hdpos)
      have h2 : (blockMain S a u b d e (JF d e 0)) ≠ [] :=
        hblockMain_ne (JF d e 0) (JF_lt hdpos)
      have h3 := List.head?_eq_some_head h2
      rw [h1] at h3
      have h4 : (blockMain S a u b d e (JF d e 0)).head h2 ∈
          blockMain S a u b d e (JF d e 0) := List.head_mem h2
      rw [Option.some.inj h3.symm] at h4
      exact h4
    have hmem2 : 2 * S + kjOf d e (JF d e 0) ∈ (List.range m).flatMap
        (fun s => blockMain S a u b d e (JF d e s)) :=
      List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hmpos, hmem⟩
    rw [hempty] at hmem2
    simp at hmem2
  have hseg1class4_ne : seg1class4 S a u d e ≠ [] := by
    intro hempty
    have hmem : S + (d - e) ∈ seg1class4 S a u d e := by
      unfold seg1class4
      rw [posSegB_mem]
      refine ⟨0, by omega, ?_⟩
      have h1 : omegaOf S a (posOf S u (d - e) + S) = d - e := by
        have h2 : ((d - e : ℕ) : ZMod S) =
            ((d - e : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := d - e) (i := 0)
          (y := d - e) hSpos hua (by omega) (by omega) h2
        simpa using h3
      simp [h1]
    rw [hempty] at hmem
    simp at hmem
  have hblockChar_ne : blockChar S a u b d e ≠ [] := by
    intro hempty
    unfold blockChar at hempty
    have hmem : 2 * S + kjOf d e (d - e) ∈ blockChar S a u b d e := by
      unfold blockChar
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      unfold segA3
      rw [posSegB_mem]
      refine ⟨0, by simp, ?_⟩
      have hkjS : kjOf d e (d - e) < S := by
        have hlt : kjOf d e (d - e) < 2 * d := kjOf_lt (by omega) he1 (le_of_lt hed)
        omega
      have h2 : ((kjOf d e (d - e) : ℕ) : ZMod S) =
          ((kjOf d e (d - e) : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
      have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := kjOf d e (d - e)) (i := 0)
        (y := kjOf d e (d - e)) hSpos hua (by omega) hkjS h2
      exact (congrArg (fun v => 2 * S + v) h3).symm
    unfold blockChar at hmem
    rw [hempty] at hmem
    simp at hmem
  have hseg1class2_ne : seg1class2 S a u d e ≠ [] := by
    intro hempty
    have hmem : S + 3 * d ∈ seg1class2 S a u d e := by
      unfold seg1class2
      rw [posSeg_mem]
      refine ⟨0, by omega, ?_⟩
      have h1 : omegaOf S a (posOf S u (a + (d - e))) = a + (d - e) :=
        omegaOf_posOf_eq hSpos hua (by omega)
      simp [h1]
      omega
    rw [hempty] at hmem
    simp at hmem
  -- flatMap head/getLast helpers
  have hflat_head : ∀ {f : ℕ → List ℕ} {Q : ℕ}, 0 < Q → f 0 ≠ [] →
      ((List.range Q).flatMap f).head? = (f 0).head? := by
    intro f Q hQ hne
    induction Q with
    | zero => omega
    | succ Q ih =>
      by_cases hQ0 : Q = 0
      · subst hQ0
        simp [hne]
      · rw [List.range_succ, List.flatMap_append]
        have hne' : ((List.range Q).flatMap f) ≠ [] := by
          intro hempty
          obtain ⟨x, hx⟩ : ∃ x, x ∈ f 0 := by
            cases hf0 : f 0 with
            | nil => exact absurd hf0 hne
            | cons y ys => exact ⟨y, by simp [hf0]⟩
          have hmem : x ∈ (List.range Q).flatMap f :=
            List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), hx⟩
          rw [hempty] at hmem
          simp at hmem
        rw [List.head?_append_of_ne_nil _ hne', ih (by omega)]
  have hflat_getLast : ∀ {f : ℕ → List ℕ} {Q : ℕ}, 0 < Q → f (Q - 1) ≠ [] →
      ((List.range Q).flatMap f).getLast? = (f (Q - 1)).getLast? := by
    intro f Q hQ hne
    have hQ1 : Q = (Q - 1) + 1 := by omega
    conv_lhs => rw [hQ1, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    exact List.getLast?_append_of_ne_nil _ hne
  -- overall chain assembly
  have htour_chain : tourVals.IsChain (valRel2 a b) := by
    rw [htour]
    have hmainC : ((List.range (d - 1)).flatMap
        (fun s => blockMain S a u b d e (JF d e s))).IsChain (valRel2 a b) :=
      hmain_chain (d - 1) le_rfl
    have hphaseC : ((List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k)).IsChain (valRel2 a b) :=
      hchainphase_chain (e - 1) le_rfl
    -- step A: W ++ phase
    have stepA : (segW S a Dk e ++ (List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k)).IsChain (valRel2 a b) := by
      by_cases he1' : e = 1
      · have hphase_empty : (List.range (e - 1)).flatMap
            (fun k => segR S a u (jk k) ++ segG S a Dk k) = [] := by
          rw [he1']
          simp
        rw [hphase_empty]
        simp only [List.append_nil]
        exact hsegW_chain
      · refine List.IsChain.append hsegW_chain hphaseC ?_
        intro x hx y hy
        have hgl2 : ((List.range (e - 1)).flatMap
            (fun k => segR S a u (jk k) ++ segG S a Dk k)).head? =
            (segR S a u (jk 0) ++ segG S a Dk 0).head? :=
          hflat_head (by omega) (by
            intro hempty
            rw [List.append_eq_nil_iff] at hempty
            unfold segR at hempty
            simp [posSeg] at hempty)
        have hgl3 : (segR S a u (jk 0) ++ segG S a Dk 0).head? =
            (segR S a u (jk 0)).head? := by
          rw [List.head?_append_of_ne_nil]
          intro hempty
          unfold segR at hempty
          simp [posSeg] at hempty
        rw [hgl2, hgl3] at hy
        exact hjW_R0 x hx y hy
    -- step B completion (e ≥ 2): last of phase is G_{e-2} last
    have stepB2 : ∀ x ∈ (segW S a Dk e ++ (List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k)).getLast?,
        ∀ y ∈ (seg1class4 S a u d e).head?, e ≥ 2 → valRel2 a b x y := by
      intro x hx y hy he2
      have hgl : (segW S a Dk e ++ (List.range (e - 1)).flatMap
          (fun k => segR S a u (jk k) ++ segG S a Dk k)).getLast? =
          ((List.range (e - 1)).flatMap
            (fun k => segR S a u (jk k) ++ segG S a Dk k)).getLast? := by
        rw [List.getLast?_append_of_ne_nil]
        exact hphase_ne (e - 1) le_rfl (by omega)
      have hneG : ∀ m, m + 1 < e → segG S a Dk m ≠ [] := by
        intro m hm hempty
        have hmem : omegaOf S a (Dk m + 1) ∈ segG S a Dk m := by
          unfold segG
          rw [posSeg_mem]
          exact ⟨0, hgap_pos m hm, by simp⟩
        rw [hempty] at hmem
        simp at hmem
      have hneRG : ∀ m, m + 1 < e → (segR S a u (jk m) ++ segG S a Dk m) ≠ [] := by
        intro m hm hempty
        rw [List.append_eq_nil_iff] at hempty
        exact hneG m hm hempty.2
      have hgl2 : ((List.range (e - 1)).flatMap
          (fun k => segR S a u (jk k) ++ segG S a Dk k)).getLast? =
          (segR S a u (jk (e - 2)) ++ segG S a Dk (e - 2)).getLast? := by
        have hne := hflat_getLast (f := fun k => segR S a u (jk k) ++ segG S a Dk k)
          (Q := e - 1) (by omega) (hneRG (e - 2) (by omega))
        have e1 : e - 1 - 1 = e - 2 := by omega
        rw [e1] at hne
        exact hne
      have hgl3 : (segR S a u (jk (e - 2)) ++ segG S a Dk (e - 2)).getLast? =
          (segG S a Dk (e - 2)).getLast? :=
        List.getLast?_append_of_ne_nil _ (hneG (e - 2) (by omega))
      rw [hgl, hgl2, hgl3] at hx
      exact hjG_c4 (e - 2) (by omega) x hx y hy

    -- step B: (W ++ phase) ++ class4
    have stepB : ((segW S a Dk e ++ (List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k)) ++
        seg1class4 S a u d e).IsChain (valRel2 a b) := by
      refine List.IsChain.append stepA hseg1class4_chain ?_
      intro x hx y hy
      by_cases he1' : e = 1
      · have hgl : (segW S a Dk e ++ (List.range (e - 1)).flatMap
            (fun k => segR S a u (jk k) ++ segG S a Dk k)).getLast? =
            (segW S a Dk e).getLast? := by
          have hphase_empty : (List.range (e - 1)).flatMap
              (fun k => segR S a u (jk k) ++ segG S a Dk k) = [] := by
            rw [he1']
            simp
          rw [hphase_empty]
          simp
        rw [hgl] at hx
        exact hjW_c4 x hx y hy he1'
      · exact stepB2 x hx y hy (by omega)
    -- step C: (stepB) ++ main
    have stepC : ((segW S a Dk e ++ (List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k) ++ seg1class4 S a u d e) ++
        (List.range (d - 1)).flatMap (fun s => blockMain S a u b d e (JF d e s))).IsChain
        (valRel2 a b) := by
      refine List.IsChain.append stepB hmainC ?_
      intro x hx y hy
      have hgl : (segW S a Dk e ++ (List.range (e - 1)).flatMap
          (fun k => segR S a u (jk k) ++ segG S a Dk k) ++
          seg1class4 S a u d e).getLast? = (seg1class4 S a u d e).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ hseg1class4_ne]
      rw [hgl, hseg1class4_last] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      have hgl2 : ((List.range (d - 1)).flatMap
          (fun s => blockMain S a u b d e (JF d e s))).head? =
          (blockMain S a u b d e (JF d e 0)).head? :=
        hflat_head (by omega) (hblockMain_ne (JF d e 0) (JF_lt hdpos))
      rw [hgl2, hblockMain_head (JF d e 0) (JF_lt hdpos)] at hy
      simp only [Option.mem_some_iff] at hy
      subst hy
      have hkj0 : kjOf d e (JF d e 0) = 2 * d - e := by
        have h1 : JF d e 0 = stepOf d e (d - e) := by
          unfold JF jEntry
          rw [zero_mul, add_zero, Nat.mod_eq_of_lt (stepOf_lt hdpos)]
        rw [h1]
        have h2 := kjOf_stepOf (J := d - e) (by omega) hdpos he1 hed
        omega
      rw [hkj0]
      unfold valRel2
      left
      omega
    -- step D: stepC ++ char
    have stepD : ((segW S a Dk e ++ (List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k) ++ seg1class4 S a u d e ++
        (List.range (d - 1)).flatMap (fun s => blockMain S a u b d e (JF d e s))) ++
        blockChar S a u b d e).IsChain (valRel2 a b) := by
      refine List.IsChain.append stepC hblockChar_chain ?_
      intro x hx y hy
      have hgl : ((List.range (d - 1)).flatMap
          (fun s => blockMain S a u b d e (JF d e s))).getLast? =
          (blockMain S a u b d e (JF d e (d - 2))).getLast? := by
        have hne := hflat_getLast (f := fun s => blockMain S a u b d e (JF d e s))
          (Q := d - 1) (by omega) (hblockMain_ne (JF d e (d - 2)) (JF_lt hdpos))
        have e1 : d - 1 - 1 = d - 2 := by omega
        rw [e1] at hne
        exact hne
      have hgl0 : (segW S a Dk e ++ (List.range (e - 1)).flatMap
          (fun k => segR S a u (jk k) ++ segG S a Dk k) ++ seg1class4 S a u d e ++
          (List.range (d - 1)).flatMap (fun s => blockMain S a u b d e (JF d e s))).getLast? =
          (blockMain S a u b d e (JF d e (d - 2))).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ (hmain_ne (d - 1) le_rfl (by omega)), hgl]
      rw [hgl0, hblockMain_last (JF d e (d - 2)) (JF_lt hdpos)] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      rw [hblockChar_head] at hy
      simp only [Option.mem_some_iff] at hy
      subst hy
      have hlastJF : JF d e (d - 2) = 0 := by
        have hsucc := JF_succ (d := d) (e := e) (s := d - 2)
        have e1 : d - 2 + 1 = d - 1 := by omega
        rw [e1, JF_last hdpos hcop_ed (le_of_lt hed) hed he1] at hsucc
        have hstep0 : stepOf d e 0 = d - e := by
          unfold stepOf
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        have hinj : JF d e (d - 2) = 0 :=
          stepOf_inj hdpos (JF_lt hdpos) (by omega : 0 < d) (le_of_lt hed)
            (by rw [hstep0]; exact hsucc.symm)
        exact hinj
      rw [hlastJF]
      have hkjchar : kjOf d e (d - e) = d + JF d e (d - 2) := by
        have h := kjOf_stepOf (J := JF d e (d - 2)) (JF_lt hdpos) hdpos he1 hed
        have hsucc := JF_succ (d := d) (e := e) (s := d - 2)
        have e1 : d - 2 + 1 = d - 1 := by omega
        rw [e1, JF_last hdpos hcop_ed (le_of_lt hed) hed he1] at hsucc
        rw [← hsucc] at h
        exact h
      rw [hkjchar, hlastJF]
      unfold valRel2
      left
      omega
    exact stepD
  -- bound: all values < 3S + d
  have hseg_lt : ∀ (r start len v : ℕ), v ∈ posSeg S a r start len → r ≤ 2 →
      v < 3 * S + d := by
    intro r start len v hv hr
    rw [posSeg_mem] at hv
    obtain ⟨i, -, rfl⟩ := hv
    have hlt : omegaOf S a (start + i) < S := omegaOf_lt hSpos
    have hrS : r * S ≤ 2 * S := Nat.mul_le_mul_right S hr
    omega
  have hsegB_lt : ∀ (r start len v : ℕ), v ∈ posSegB S a r start len → r ≤ 2 →
      v < 3 * S + d := by
    intro r start len v hv hr
    rw [posSegB_mem] at hv
    obtain ⟨i, -, rfl⟩ := hv
    have hlt : omegaOf S a (start + S - i) < S := omegaOf_lt hSpos
    have hrS : r * S ≤ 2 * S := Nat.mul_le_mul_right S hr
    omega
  have htour_bound : ∀ v ∈ tourVals, v < 3 * S + d := by
    intro v hv
    rw [htour] at hv
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hv
    rcases hv with ((((hv | hv) | hv) | hv) | hv)
    · exact hseg_lt 0 _ _ v hv (by omega)
    · obtain ⟨k, hk, hvk⟩ := hv
      rcases hvk with hvk | hvk
      · exact hseg_lt 1 _ _ v hvk (by omega)
      · exact hseg_lt 0 _ _ v hvk (by omega)
    · exact hsegB_lt 1 _ _ v hv (by omega)
    · obtain ⟨s, hs, hvs⟩ := hv
      unfold blockMain at hvs
      simp only [List.mem_append, List.mem_singleton] at hvs
      rcases hvs with ((hvs | hvs) | hvs) | hvs
      · exact hsegB_lt 2 _ _ v hvs (by omega)
      · subst hvs
        have hlt : JF d e s < d := JF_lt hdpos
        omega
      · exact hseg_lt 2 _ _ v hvs (by omega)
      · unfold seg1main at hvs
        by_cases hJc : JF d e s < d - e + 1
        · rw [if_pos hJc] at hvs
          exact hsegB_lt 1 _ _ v hvs (by omega)
        · rw [if_neg hJc] at hvs
          exact hsegB_lt 1 _ _ v hvs (by omega)
    · unfold blockChar at hv
      simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with ((hv | hv) | hv) | hv
      · exact hsegB_lt 2 _ _ v hv (by omega)
      · omega
      · exact hseg_lt 2 _ _ v hv (by omega)
      · exact hseg_lt 1 _ _ v hv (by omega)
  -- lengths
  have hsegW_len : (segW S a Dk e).length = Dk 0 + S - Dk (e - 1) := by
    unfold segW
    exact posSeg_length
  have hsegG_len : ∀ m, (segG S a Dk m).length = Dk (m + 1) - Dk m := by
    intro m
    unfold segG
    exact posSeg_length
  have hsegR_len : ∀ j, (segR S a u j).length = 4 := by
    intro j
    unfold segR
    exact posSeg_length
  have hseg1class4_len : (seg1class4 S a u d e).length = 4 := by
    unfold seg1class4
    exact posSegB_length
  have hsegA3_len : ∀ J, (segA3 S a u d e J).length = if J < d - e then 3 else 5 := by
    intro J
    unfold segA3
    exact posSegB_length
  have hsegPair3_len : ∀ J, (segPair3 S a u b J).length = 2 := by
    intro J
    unfold segPair3
    exact posSeg_length
  have hseg1main_len : ∀ J, (seg1main S a u b d e J).length =
      if J < d - e + 1 then 5 else 3 := by
    intro J
    unfold seg1main
    by_cases hJc : J < d - e + 1
    · rw [if_pos hJc, if_pos hJc]
      exact posSegB_length
    · rw [if_neg hJc, if_neg hJc]
      exact posSegB_length
  have hseg1class2_len : (seg1class2 S a u d e).length = 3 := by
    unfold seg1class2
    exact posSeg_length
  have hblockMain_len : ∀ J, J ≠ d - e → (blockMain S a u b d e J).length = 11 := by
    intro J hne
    unfold blockMain
    rw [List.length_append, List.length_append, List.length_append,
      hsegA3_len J, hsegPair3_len J, hseg1main_len J]
    simp only [List.length_singleton]
    by_cases hJc : J < d - e + 1
    · by_cases hJc2 : J < d - e
      · rw [if_pos hJc2, if_pos hJc]
      · have hlt : d - e < J := by omega
        omega
    · rw [if_neg hJc]
      have h1 : ¬ J < d - e := by omega
      rw [if_neg h1]
  have hblockChar_len : (blockChar S a u b d e).length = 11 := by
    unfold blockChar
    rw [List.length_append, List.length_append, List.length_append,
      hsegA3_len (d - e), hsegPair3_len (d - e), hseg1class2_len]
    simp only [List.length_singleton]
    have h1 : ¬ (d - e < d - e) := by omega
    rw [if_neg h1]
  have hperm_JF : (List.range d).map (JF d e) ≈ List.range d := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
    · apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      exact JF_inj hdpos hcop_ed (le_of_lt hed) hx hy hxy
    · intro x
      constructor
      · intro hx
        rw [List.mem_map] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [List.mem_range] at hk
        exact List.mem_range.mpr (JF_lt hdpos)
      · intro hx
        rw [List.mem_range] at hx
        obtain ⟨s, hs, hseq⟩ := JF_surj hdpos hcop_ed (le_of_lt hed) hx
        exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, hseq⟩
  have hlenfun : ∀ J, (seg1main S a u b d e J).length = if J < d - e + 1 then 5 else 3 := by
    intro J
    exact hseg1main_len J
  have hcount_seg1 : ((List.range d).map (fun J => if J < d - e + 1 then 5 else 3)).sum =
      5 * (d - e + 1) + 3 * (e - 1) := by
    have htel : ∀ m, m ≤ d →
        ((List.range m).map (fun J => if J < d - e + 1 then 5 else 3)).sum =
          5 * min m (d - e + 1) + 3 * (m - min m (d - e + 1)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' : m ≤ d := by omega
        rw [List.sum_range_succ, ih hm']
        by_cases hmem : m < d - e + 1
        · rw [if_pos hmem]
          have e1 : min m (d - e + 1) = m := Nat.min_eq_left (le_of_lt hmem)
          have e2 : min (m + 1) (d - e + 1) = m + 1 := Nat.min_eq_left hmem
          rw [e1, e2]
          omega
        · rw [if_neg hmem]
          have hle : d - e + 1 ≤ m := by omega
          have e1 : min m (d - e + 1) = d - e + 1 := Nat.min_eq_right hle
          have e2 : min (m + 1) (d - e + 1) = d - e + 1 :=
            Nat.min_eq_right (le_trans hle (Nat.le_succ m))
          rw [e1, e2]
          omega
    rw [htel d le_rfl]
    have hmin : min d (d - e + 1) = d - e + 1 := Nat.min_eq_right (by omega)
    rw [hmin]
    omega
  have hsum_seg1main : ((List.range (d - 1)).map
      (fun s => (seg1main S a u b d e (JF d e s)).length)).sum =
      5 * (d - e) + 3 * (e - 1) := by
    have hmap : ((List.range d).map (fun s => (seg1main S a u b d e (JF d e s)).length)) =
        ((List.range d).map (JF d e)).map (fun J => (seg1main S a u b d e J).length) := by
      rw [List.map_map]
      rfl
    have hsum_d : ((List.range d).map (fun s => (seg1main S a u b d e (JF d e s)).length)).sum =
        5 * (d - e + 1) + 3 * (e - 1) := by
      rw [hmap, (hperm_JF.map _).sum_eq]
      have e1 : ((List.range d).map (fun J => (seg1main S a u b d e J).length)) =
          ((List.range d).map (fun J => if J < d - e + 1 then 5 else 3)) := by
        apply List.map_congr_left
        intro J _
        exact hseg1main_len J
      rw [e1]
      exact hcount_seg1
    have hsplit : (List.range d) = (List.range (d - 1)) ++ [d - 1] := by
      conv_lhs => rw [show d = (d - 1) + 1 from by omega]
      rw [List.range_succ]
    have hmap2 : ((List.range d).map (fun s => (seg1main S a u b d e (JF d e s)).length)) =
        ((List.range (d - 1)).map (fun s => (seg1main S a u b d e (JF d e s)).length)) ++
        [(seg1main S a u b d e (JF d e (d - 1))).length] := by
      conv_lhs => rw [hsplit]
      rw [List.map_append]
      simp
    rw [hmap2, List.sum_append] at hsum_d
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum_d
    have hlast : (seg1main S a u b d e (JF d e (d - 1))).length = 5 := by
      rw [hseg1main_len, JF_last hdpos hcop_ed (le_of_lt hed) hed he1]
      have : d - e < d - e + 1 := by omega
      rw [if_pos this]
    rw [hlast] at hsum_d
    omega
  have htour_length : tourVals.length = 3 * S + d := by
    rw [htour]
    have hlenW : (segW S a Dk e).length = Dk 0 + S - Dk (e - 1) := hsegW_len
    have hphase_len : ((List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k)).length = 4 * (e - 1) + (Dk (e - 1) - Dk 0) := by
      rw [List.length_flatMap]
      have htel : ∀ m, m ≤ e - 1 →
          ((List.range m).map (fun k => (segR S a u (jk k) ++ segG S a Dk k).length)).sum =
            4 * m + (Dk m - Dk 0) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hm' : m ≤ e - 1 := by omega
          rw [List.sum_range_succ, ih hm']
          have h1 : (segR S a u (jk m) ++ segG S a Dk m).length =
              4 + (Dk (m + 1) - Dk m) := by
            rw [List.length_append, hsegR_len, hsegG_len]
          rw [h1]
          have hle : Dk 0 ≤ Dk m := hDk_mono 0 m (by omega) (by omega)
          have hle2 : Dk m ≤ Dk (m + 1) := hDk_mono m (m + 1) (by omega) (by omega)
          omega
      have hmap : (List.map (fun k => (segR S a u (jk k) ++ segG S a Dk k).length)
          (List.range (e - 1))) =
          (List.range (e - 1)).map (fun k => (segR S a u (jk k) ++ segG S a Dk k).length) := rfl
      rw [hmap, htel (e - 1) le_rfl]
    have hmain_len : ((List.range (d - 1)).flatMap
        (fun s => blockMain S a u b d e (JF d e s))).length = 11 * (d - 1) := by
      rw [List.length_flatMap]
      have htel : ∀ m, m ≤ d - 1 → ((List.range m).map
          (fun s => (blockMain S a u b d e (JF d e s)).length)).sum = 11 * m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hm' : m ≤ d - 1 := by omega
          rw [List.sum_range_succ, ih hm']
          have hne : JF d e m ≠ d - e := JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 (by omega)
          rw [hblockMain_len (JF d e m) hne]
          omega
      have hmap2 : (List.map (fun s => (blockMain S a u b d e (JF d e s)).length)
          (List.range (d - 1))) =
          (List.range (d - 1)).map (fun s => (blockMain S a u b d e (JF d e s)).length) := rfl
      rw [hmap2, htel (d - 1) le_rfl]
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      hlenW, hphase_len, hseg1class4_len, hmain_len, hblockChar_len]
    have hle1 : Dk 0 ≤ Dk (e - 1) := hDk_mono 0 (e - 1) (by omega) (by omega)
    have hlt1 : Dk (e - 1) < S := hDk_lt (e - 1) (by omega)
    omega
  -- nodup of individual segments
  have hsegW_nodup : (segW S a Dk e).Nodup := by
    unfold segW
    apply posSeg_nodup hSpos hua
    have h1 : Dk (e - 1) < S := hDk_lt (e - 1) (by omega)
    have h2 : Dk 0 < S := hDk_lt 0 (by omega)
    have hmono : Dk 0 ≤ Dk (e - 1) := hDk_mono 0 (e - 1) (by omega) (by omega)
    have h3 : Dk 0 + S - Dk (e - 1) ≤ S := by omega
    exact h3
  have hsegG_nodup : ∀ m, m + 1 < e → (segG S a Dk m).Nodup := by
    intro m hm
    unfold segG
    apply posSeg_nodup hSpos hua
    have h1 : Dk (m + 1) < S := hDk_lt (m + 1) hm
    have h2 : Dk m ≤ Dk (m + 1) := hDk_mono m (m + 1) (by omega) hm
    omega
  have hsegR_nodup : ∀ j, (segR S a u j).Nodup := by
    intro j
    unfold segR
    apply posSeg_nodup hSpos hua
    omega
  have hseg1class4_nodup : (seg1class4 S a u d e).Nodup := by
    unfold seg1class4
    apply posSegB_nodup hSpos hua
    omega
  have hsegA3_nodup : ∀ J, (segA3 S a u d e J).Nodup := by
    intro J
    unfold segA3
    apply posSegB_nodup hSpos hua
    by_cases hJc : J < d - e <;> simp [hJc] <;> omega
  have hsegPair3_nodup : ∀ J, (segPair3 S a u b J).Nodup := by
    intro J
    unfold segPair3
    apply posSeg_nodup hSpos hua
    omega
  have hseg1main_nodup : ∀ J, (seg1main S a u b d e J).Nodup := by
    intro J
    unfold seg1main
    by_cases hJc : J < d - e + 1
    · rw [if_pos hJc]
      apply posSegB_nodup hSpos hua
      omega
    · rw [if_neg hJc]
      apply posSegB_nodup hSpos hua
      omega
  have hseg1class2_nodup : (seg1class2 S a u d e).Nodup := by
    unfold seg1class2
    apply posSeg_nodup hSpos hua
    omega
  -- posOf characterization helper
  have hposOf_omega : ∀ t, posOf S u (omegaOf S a t) = t % S := by
    intro t
    have h := posOf_omegaOf_modeq (S := S) (a := a) (u := u) (t := t) hua
    have hlt1 : posOf S u (omegaOf S a t) < S := posOf_lt hSpos
    have h2 : posOf S u (omegaOf S a t) % S = t % S := h
    rw [Nat.mod_eq_of_lt hlt1] at h2
    exact h2
  have hmem_row0 : ∀ (start len v : ℕ), v ∈ posSeg S a 0 start len →
      ∃ i, i < len ∧ posOf S u v = (start + i) % S := by
    intro start len v hv
    rw [posSeg_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    refine ⟨i, hi, ?_⟩
    have hmod : (0 * S + omegaOf S a (start + i)) % S = omegaOf S a (start + i) := by
      simp [Nat.mod_eq_of_lt (omegaOf_lt hSpos (t := start + i) (a := a))]
    rw [show (0 * S + omegaOf S a (start + i)) = omegaOf S a (start + i) from by simp]
    exact hposOf_omega _
  have hpos_G : ∀ m, m + 1 < e → ∀ v ∈ segG S a Dk m,
      Dk m < posOf S u v ∧ posOf S u v ≤ Dk (m + 1) := by
    intro m hm v hv
    unfold segG at hv
    obtain ⟨i, hi, hpos⟩ := hmem_row0 (Dk m + 1) (Dk (m + 1) - Dk m) v hv
    have hlt : Dk m + 1 + i < S := by
      have h1 : Dk (m + 1) < S := hDk_lt (m + 1) hm
      have h2 : Dk m ≤ Dk (m + 1) := hDk_mono m (m + 1) (by omega) hm
      omega
    rw [Nat.mod_eq_of_lt hlt] at hpos
    omega
  have hpos_W : ∀ v ∈ segW S a Dk e,
      (Dk (e - 1) < posOf S u v ∧ posOf S u v < S) ∨ posOf S u v ≤ Dk 0 := by
    intro v hv
    unfold segW at hv
    obtain ⟨i, hi, hpos⟩ := hmem_row0 (Dk (e - 1) + 1) (Dk 0 + S - Dk (e - 1)) v hv
    have h1 : Dk (e - 1) + 1 + i ≤ Dk 0 + S := by
      have hmono : Dk 0 ≤ Dk (e - 1) := hDk_mono 0 (e - 1) (by omega) (by omega)
      omega
    by_cases hlt : Dk (e - 1) + 1 + i < S
    · rw [Nat.mod_eq_of_lt hlt] at hpos
      left
      omega
    · right
      have e1 : (Dk (e - 1) + 1 + i) % S = Dk (e - 1) + 1 + i - S := by
        have h2 : Dk (e - 1) + 1 + i = (Dk (e - 1) + 1 + i - S) + S := by omega
        conv_lhs => rw [h2]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by
          have hmono : Dk 0 ≤ Dk (e - 1) := hDk_mono 0 (e - 1) (by omega) (by omega)
          have hltS : Dk (e - 1) < S := hDk_lt (e - 1) (by omega)
          omega)]
      rw [e1] at hpos
      omega
  have hrow0_disj : ∀ v, v ∈ segW S a Dk e →
      (∀ m, m + 1 < e → v ∉ segG S a Dk m) ∧
      (∀ m₁ m₂, m₁ + 1 < e → m₂ + 1 < e → m₁ < m₂ → v ∈ segG S a Dk m₁ →
        v ∉ segG S a Dk m₂) := by
    intro v hvW
    have hW1 := hpos_W v hvW
    have hW2 : ∀ m, m + 1 < e → v ∉ segG S a Dk m := by
      intro m hm hv
      have hG := hpos_G m hm v hv
      have hmono1 : Dk 0 ≤ Dk m := hDk_mono 0 m (by omega) (by omega)
      have hmono2 : Dk (m + 1) ≤ Dk (e - 1) := hDk_mono (m + 1) (e - 1) (by omega) (by omega)
      rcases hW1 with h | h <;> omega
    refine ⟨hW2, ?_⟩
    intro m₁ m₂ hm₁ hm₂ hlt hv1 hv2
    have hG1 := hpos_G m₁ hm₁ v hv1
    have hG2 := hpos_G m₂ hm₂ v hv2
    have hmono : Dk (m₁ + 1) ≤ Dk m₂ := hDk_mono (m₁ + 1) m₂ (by omega) (by omega)
    omega
  -- membership offset formulas (row 1 and row 2 pieces) for disjointness
  have hoffR : ∀ j, j < d → ∀ v ∈ segR S a u j,
      v = S + j ∨ v = S + (a + j) ∨ v = S + (2 * a + j) ∨ v = S + (d + e + j) := by
    intro j hj v hv
    unfold segR at hv
    rw [posSeg_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    interval_cases i
    · refine Or.inl ?_
      have h0 : omegaOf S a (posOf S u j + 0) = j :=
        by simpa using omegaOf_posOf_eq hSpos hua (by omega : j < S)
      rw [h0]; ring_nf
    · refine Or.inr (Or.inl ?_)
      have h1 : omegaOf S a (posOf S u j + 1) = a + j := by
        apply hoff_add j 1 (a + j) (by omega) (by omega)
        push_cast; rw [hcast_a]; ring
      rw [h1]; ring_nf
    · refine Or.inr (Or.inr (Or.inl ?_))
      have h2 : omegaOf S a (posOf S u j + 2) = 2 * a + j := by
        apply hoff_add j 2 (2 * a + j) (by omega) (by omega)
        push_cast; rw [hcast_a]; push_cast; ring
      rw [h2]; ring_nf
    · refine Or.inr (Or.inr (Or.inr ?_))
      have h3 : omegaOf S a (posOf S u j + 3) = d + e + j := by
        apply hoff_add j 3 (d + e + j) (by omega) (by omega)
        push_cast; rw [hcast_a]; linear_combination -hcast5
      rw [h3]; ring_nf
  have hoffc4 : ∀ v ∈ seg1class4 S a u d e,
      v = S + (d - e) ∨ v = S + 4 * d ∨ v = S + (2 * d - e) ∨ v = S + 5 * d := by
    intro v hv
    unfold seg1class4 at hv
    rw [posSegB_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    interval_cases i
    · refine Or.inl ?_
      have h0 : omegaOf S a (posOf S u (d - e) + S - 0) = d - e := by
        have h2 : ((d - e : ℕ) : ZMod S) =
            ((d - e : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u) (x := d - e) (i := 0)
          (y := d - e) hSpos hua (by omega) (by omega) h2
        simpa using h3
      rw [h0]; ring_nf
    · refine Or.inr (Or.inl ?_)
      have h1 : omegaOf S a (posOf S u (d - e) + S - 1) = 4 * d := by
        apply hoff_sub (d - e) 1 (4 * d) (by omega) (by omega) (by omega)
        rw [hcast_a]
        have hde : e ≤ d := by omega
        have hsub : ((d - e : ℕ) : ZMod S) = (d : ZMod S) - e := by
          exact_mod_cast Nat.cast_sub hde
        rw [hsub]; push_cast; linear_combination hcast5
      rw [h1]; ring_nf
    · refine Or.inr (Or.inr (Or.inl ?_))
      have h2 : omegaOf S a (posOf S u (d - e) + S - 2) = 2 * d - e := by
        apply hoff_sub (d - e) 2 (2 * d - e) (by omega) (by omega) (by omega)
        rw [hcast_a]
        have hde : e ≤ d := by omega
        have hsub : ((d - e : ℕ) : ZMod S) = (d : ZMod S) - e := by
          exact_mod_cast Nat.cast_sub hde
        have hsub2 : ((2 * d - e : ℕ) : ZMod S) = 2 * (d : ZMod S) - e := by
          rw [Nat.cast_sub (by omega : e ≤ 2 * d)]; push_cast; ring
        rw [hsub, hsub2]; push_cast; linear_combination hcast5
      rw [h2]; ring_nf
    · refine Or.inr (Or.inr (Or.inr ?_))
      have h3 : omegaOf S a (posOf S u (d - e) + S - 3) = 5 * d := by
        apply hoff_sub (d - e) 3 (5 * d) (by omega) (by omega) (by omega)
        rw [hcast_a]
        have hde : e ≤ d := by omega
        have hsub : ((d - e : ℕ) : ZMod S) = (d : ZMod S) - e := by
          exact_mod_cast Nat.cast_sub hde
        rw [hsub]; push_cast; linear_combination 2 * hcast5
      rw [h3]; ring_nf
  have hoffc2 : ∀ v ∈ seg1class2 S a u d e,
      v = S + 3 * d ∨ v = S + (5 * d + e) ∨ v = S + 2 * d := by
    intro v hv
    unfold seg1class2 at hv
    rw [posSeg_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    interval_cases i
    · refine Or.inl ?_
      have h0 : omegaOf S a (posOf S u (a + (d - e)) + 0) = a + (d - e) := by
        simpa using omegaOf_posOf_eq hSpos hua (by omega : a + (d - e) < S)
      rw [h0]
      have e1 : a + (d - e) = 3 * d := by omega
      rw [e1]; ring_nf
    · refine Or.inr (Or.inl ?_)
      have h1 : omegaOf S a (posOf S u (a + (d - e)) + 1) = 5 * d + e := by
        apply hoff_add (a + (d - e)) 1 (5 * d + e) (by omega) (by omega)
        have hde : e ≤ d := by omega
        have hsub : ((d - e : ℕ) : ZMod S) = (d : ZMod S) - e := by
          exact_mod_cast Nat.cast_sub hde
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hcast_a, hsub]; push_cast; ring
      rw [h1]; ring_nf
    · refine Or.inr (Or.inr ?_)
      have h2 : omegaOf S a (posOf S u (a + (d - e)) + 2) = 2 * d := by
        apply hoff_add (a + (d - e)) 2 (2 * d) (by omega) (by omega)
        have hde : e ≤ d := by omega
        have hsub : ((d - e : ℕ) : ZMod S) = (d : ZMod S) - e := by
          exact_mod_cast Nat.cast_sub hde
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hcast_a, hsub]; push_cast; linear_combination -hcast5
      rw [h2]; ring_nf
  have hoffA : ∀ J, J < d → ∀ v ∈ segA3 S a u d e J,
      (J < d - e ∧ (v = 2 * S + (d + e + J) ∨ v = 2 * S + (J + 4 * d + 2 * e) ∨
        v = 2 * S + (a + J))) ∨
      (¬ J < d - e ∧ (v = 2 * S + (e + J) ∨ v = 2 * S + (J + 3 * d + 2 * e) ∨
        v = 2 * S + (J + d + e) ∨ v = 2 * S + (J + 4 * d + 2 * e) ∨
        v = 2 * S + (a + J))) := by
    intro J hJ v hv
    by_cases hJc : J < d - e
    · refine Or.inl ⟨hJc, ?_⟩
      have hkj : kjOf d e J = d + e + J := by unfold kjOf; rw [if_pos hJc]
      unfold segA3 at hv
      rw [if_pos hJc, posSegB_mem] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have hkjS : kjOf d e J < S := by
        have := kjOf_lt hJ he1 (le_of_lt hed); omega
      rw [hkj] at *
      interval_cases i
      · refine Or.inl ?_
        have h0 : omegaOf S a (posOf S u (d + e + J) + S - 0) = d + e + J := by
          have h2 : ((d + e + J : ℕ) : ZMod S) =
              ((d + e + J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
          have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u)
            (x := d + e + J) (i := 0) (y := d + e + J) hSpos hua (by omega) (by omega) h2
          simpa using h3
        rw [h0]
      · refine Or.inr (Or.inl ?_)
        have h1 : omegaOf S a (posOf S u (d + e + J) + S - 1) = J + 4 * d + 2 * e := by
          apply hoff_sub (d + e + J) 1 (J + 4 * d + 2 * e) (by omega) (by omega) (by omega)
          simp only [Nat.cast_add, Nat.cast_ofNat]
          rw [hcast_a]; push_cast; linear_combination hcast5
        rw [h1]
      · refine Or.inr (Or.inr ?_)
        have h2 : omegaOf S a (posOf S u (d + e + J) + S - 2) = a + J := by
          apply hoff_sub (d + e + J) 2 (a + J) (by omega) (by omega) (by omega)
          simp only [Nat.cast_add, Nat.cast_ofNat]
          rw [hcast_a]; push_cast; linear_combination hcast5
        rw [h2]
    · refine Or.inr ⟨hJc, ?_⟩
      have hkj : kjOf d e J = e + J := by unfold kjOf; rw [if_neg hJc]
      unfold segA3 at hv
      rw [if_neg hJc, posSegB_mem] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      rw [hkj] at *
      interval_cases i
      · refine Or.inl ?_
        have h0 : omegaOf S a (posOf S u (e + J) + S - 0) = e + J := by
          have h2 : ((e + J : ℕ) : ZMod S) =
              ((e + J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
          have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u)
            (x := e + J) (i := 0) (y := e + J) hSpos hua (by omega) (by omega) h2
          simpa using h3
        rw [h0]
      · refine Or.inr (Or.inl ?_)
        have h1 : omegaOf S a (posOf S u (e + J) + S - 1) = J + 3 * d + 2 * e := by
          apply hoff_sub (e + J) 1 (J + 3 * d + 2 * e) (by omega) (by omega) (by omega)
          simp only [Nat.cast_add, Nat.cast_ofNat]
          rw [hcast_a]; push_cast; linear_combination hcast5
        rw [h1]
      · refine Or.inr (Or.inr (Or.inl ?_))
        have h2 : omegaOf S a (posOf S u (e + J) + S - 2) = J + d + e := by
          apply hoff_sub (e + J) 2 (J + d + e) (by omega) (by omega) (by omega)
          simp only [Nat.cast_add, Nat.cast_ofNat]
          rw [hcast_a]; push_cast; linear_combination hcast5
        rw [h2]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        have h3 : omegaOf S a (posOf S u (e + J) + S - 3) = J + 4 * d + 2 * e := by
          apply hoff_sub (e + J) 3 (J + 4 * d + 2 * e) (by omega) (by omega) (by omega)
          simp only [Nat.cast_add, Nat.cast_ofNat]
          rw [hcast_a]; push_cast; linear_combination 2 * hcast5
        rw [h3]
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have h4 : omegaOf S a (posOf S u (e + J) + S - 4) = a + J := by
          apply hoff_sub (e + J) 4 (a + J) (by omega) (by omega) (by omega)
          simp only [Nat.cast_add, Nat.cast_ofNat]
          rw [hcast_a]; push_cast; linear_combination 2 * hcast5
        rw [h4]
  have hoffPair : ∀ J, J < d → ∀ v ∈ segPair3 S a u b J,
      v = 2 * S + (b + J) ∨ v = 2 * S + J := by
    intro J hJ v hv
    unfold segPair3 at hv
    rw [posSeg_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    interval_cases i
    · refine Or.inl ?_
      have h0 : omegaOf S a (posOf S u (b + J) + 0) = b + J := by
        simpa using omegaOf_posOf_eq hSpos hua (by omega : b + J < S)
      rw [h0]
    · refine Or.inr ?_
      have h1 : omegaOf S a (posOf S u (b + J) + 1) = J := by
        apply hoff_add (b + J) 1 J (by omega) (by omega)
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hb3_cast, hcast_a]; push_cast; linear_combination -hcast5
      rw [h1]
  have hoffM1 : ∀ J, J < d → J < d - e + 1 → ∀ v ∈ seg1main S a u b d e J,
      v = S + (a + J) ∨ v = S + J ∨ v = S + (J + 3 * d + e) ∨ v = S + (J + d) ∨
        v = S + (J + 4 * d + e) := by
    intro J hJ hJc v hv
    unfold seg1main at hv
    rw [if_pos hJc, posSegB_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    interval_cases i
    · refine Or.inl ?_
      have h0 : omegaOf S a (posOf S u (a + J) + S - 0) = a + J := by
        have h2 : ((a + J : ℕ) : ZMod S) =
            ((a + J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u)
          (x := a + J) (i := 0) (y := a + J) hSpos hua (by omega) (by omega) h2
        simpa using h3
      rw [h0]; ring_nf
    · refine Or.inr (Or.inl ?_)
      have h1 : omegaOf S a (posOf S u (a + J) + S - 1) = J := by
        apply hoff_sub (a + J) 1 J (by omega) (by omega) (by omega)
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hcast_a]; push_cast; ring
      rw [h1]; ring_nf
    · refine Or.inr (Or.inr (Or.inl ?_))
      have h2 : omegaOf S a (posOf S u (a + J) + S - 2) = J + 3 * d + e := by
        apply hoff_sub (a + J) 2 (J + 3 * d + e) (by omega) (by omega) (by omega)
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hcast_a]; push_cast; linear_combination hcast5
      rw [h2]; ring_nf
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      have h3 : omegaOf S a (posOf S u (a + J) + S - 3) = J + d := by
        apply hoff_sub (a + J) 3 (J + d) (by omega) (by omega) (by omega)
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hcast_a]; push_cast; linear_combination hcast5
      rw [h3]; ring_nf
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      have h4 : omegaOf S a (posOf S u (a + J) + S - 4) = J + 4 * d + e := by
        apply hoff_sub (a + J) 4 (J + 4 * d + e) (by omega) (by omega) (by omega)
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hcast_a]; push_cast; linear_combination 2 * hcast5
      rw [h4]; ring_nf
  have hoffM2 : ∀ J, J < d → ¬ J < d - e + 1 → ∀ v ∈ seg1main S a u b d e J,
      v = S + (b + J) ∨ v = S + (d + J) ∨ v = S + (J + 4 * d + e) := by
    intro J hJ hJc v hv
    unfold seg1main at hv
    rw [if_neg hJc, posSegB_mem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    interval_cases i
    · refine Or.inl ?_
      have h0 : omegaOf S a (posOf S u (b + J) + S - 0) = b + J := by
        have h2 : ((b + J : ℕ) : ZMod S) =
            ((b + J : ℕ) : ZMod S) - ((0 : ℕ) : ZMod S) * (a : ZMod S) := by simp
        have h3 := omegaOf_posOf_add_S_sub_eq (S := S) (a := a) (u := u)
          (x := b + J) (i := 0) (y := b + J) hSpos hua (by omega) (by omega) h2
        simpa using h3
      rw [h0]; ring_nf
    · refine Or.inr (Or.inl ?_)
      have h1 : omegaOf S a (posOf S u (b + J) + S - 1) = d + J := by
        apply hoff_sub (b + J) 1 (d + J) (by omega) (by omega) (by omega)
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hb3_cast, hcast_a]; push_cast; ring
      rw [h1]; ring_nf
    · refine Or.inr (Or.inr ?_)
      have h2 : omegaOf S a (posOf S u (b + J) + S - 2) = J + 4 * d + e := by
        apply hoff_sub (b + J) 2 (J + 4 * d + e) (by omega) (by omega) (by omega)
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [hb3_cast, hcast_a]; push_cast; linear_combination hcast5
      rw [h2]; ring_nf
  -- disjointness within row 1: segR pieces, seg1class4, seg1main pieces, seg1class2
  have hR_disj : ∀ m₁ m₂ : ℕ, m₁ + 1 < e → m₂ + 1 < e → m₁ ≠ m₂ →
      ∀ v ∈ segR S a u (jk m₁), v ∉ segR S a u (jk m₂) := by
    intro m₁ m₂ hm₁ hm₂ hne v hv1 hv2
    have hj1 : jk m₁ < d := hjk_lt m₁ (by omega)
    have hj2 : jk m₂ < d := hjk_lt m₂ (by omega)
    have h1 := hoffR (jk m₁) hj1 v hv1
    have h2 := hoffR (jk m₂) hj2 v hv2
    have hge1 : d - e ≤ jk m₁ := hjk_ge m₁ (by omega)
    have hge2 : d - e ≤ jk m₂ := hjk_ge m₂ (by omega)
    have hinj : jk m₁ ≠ jk m₂ := fun h => hne (hjk_inj m₁ m₂ (by omega) (by omega) h)
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;> omega
  have hRclass4_disj : ∀ m : ℕ, m + 1 < e → ∀ v ∈ segR S a u (jk m),
      v ∉ seg1class4 S a u d e := by
    intro m hm v hv1 hv2
    have hj : jk m < d := hjk_lt m (by omega)
    have hge : d - e ≤ jk m := hjk_ge m (by omega)
    have h1 := hoffR (jk m) hj v hv1
    have h2 := hoffc4 v hv2
    have hb1 : a + jk m < 3 * d + e := by omega
    have hb2 : 3 * d ≤ a + jk m := by omega
    have hne_j : jk m ≠ d - e := by
      intro hcontra
      have hlast : jk (e - 1) = d - e := hjk_last
      have heq : jk m = jk (e - 1) := by rw [hcontra, hlast]
      have := hjk_inj m (e - 1) (by omega) (by omega) heq
      omega
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;> omega
  have hRmain_disj : ∀ m : ℕ, m + 1 < e → ∀ s : ℕ, s < d - 1 →
      ∀ v ∈ segR S a u (jk m), v ∉ seg1main S a u b d e (JF d e s) := by
    intro m hm s hs v hv1 hv2
    have hj : jk m < d := hjk_lt m (by omega)
    have hge : d - e ≤ jk m := hjk_ge m (by omega)
    have hJF : JF d e s < d := JF_lt hdpos
    have hne : JF d e s ≠ d - e := JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs
    have h1 := hoffR (jk m) hj v hv1
    have hb1 : a + jk m < 3 * d + e := by omega
    have hb2 : 3 * d ≤ a + jk m := by omega
    by_cases hJc : JF d e s < d - e + 1
    · have h2 := hoffM1 (JF d e s) hJF hJc v hv2
      rcases h1 with rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h | h <;> omega
    · have h2 := hoffM2 (JF d e s) hJF hJc v hv2
      rcases h1 with rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h <;> omega
  have hRclass2_disj : ∀ m : ℕ, m + 1 < e → ∀ v ∈ segR S a u (jk m),
      v ∉ seg1class2 S a u d e := by
    intro m hm v hv1 hv2
    have hj : jk m < d := hjk_lt m (by omega)
    have hge : d - e ≤ jk m := hjk_ge m (by omega)
    have h1 := hoffR (jk m) hj v hv1
    have h2 := hoffc2 v hv2
    have hne_j : jk m ≠ d - e := by
      intro hcontra
      have hlast : jk (e - 1) = d - e := hjk_last
      have heq : jk m = jk (e - 1) := by rw [hcontra, hlast]
      have := hjk_inj m (e - 1) (by omega) (by omega) heq
      omega
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> omega
  have hc4main_disj : ∀ s : ℕ, s < d - 1 →
      ∀ v ∈ seg1class4 S a u d e, v ∉ seg1main S a u b d e (JF d e s) := by
    intro s hs v hv1 hv2
    have hJF : JF d e s < d := JF_lt hdpos
    have hne : JF d e s ≠ d - e := JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs
    have h1 := hoffc4 v hv1
    by_cases hJc : JF d e s < d - e + 1
    · have h2 := hoffM1 (JF d e s) hJF hJc v hv2
      rcases h1 with rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h | h <;> omega
    · have h2 := hoffM2 (JF d e s) hJF hJc v hv2
      rcases h1 with rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h <;> omega
  have hc4class2_disj : ∀ v ∈ seg1class4 S a u d e, v ∉ seg1class2 S a u d e := by
    intro v hv1 hv2
    have h1 := hoffc4 v hv1
    have h2 := hoffc2 v hv2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> omega
  have hmainmain_disj : ∀ s₁ s₂ : ℕ, s₁ < d - 1 → s₂ < d - 1 → s₁ ≠ s₂ →
      ∀ v ∈ seg1main S a u b d e (JF d e s₁), v ∉ seg1main S a u b d e (JF d e s₂) := by
    intro s₁ s₂ hs₁ hs₂ hne v hv1 hv2
    have hJ1 : JF d e s₁ < d := JF_lt hdpos
    have hJ2 : JF d e s₂ < d := JF_lt hdpos
    have hne1 : JF d e s₁ ≠ d - e := JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs₁
    have hne2 : JF d e s₂ ≠ d - e := JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs₂
    have hinj : JF d e s₁ ≠ JF d e s₂ := fun h =>
      hne (JF_inj hdpos hcop_ed (le_of_lt hed) (by omega) (by omega) h)
    by_cases hJc1 : JF d e s₁ < d - e + 1 <;> by_cases hJc2 : JF d e s₂ < d - e + 1
    · have h1 := hoffM1 (JF d e s₁) hJ1 hJc1 v hv1
      have h2 := hoffM1 (JF d e s₂) hJ2 hJc2 v hv2
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h | h <;> omega
    · have h1 := hoffM1 (JF d e s₁) hJ1 hJc1 v hv1
      have h2 := hoffM2 (JF d e s₂) hJ2 hJc2 v hv2
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h <;> omega
    · have h1 := hoffM2 (JF d e s₁) hJ1 hJc1 v hv1
      have h2 := hoffM1 (JF d e s₂) hJ2 hJc2 v hv2
      rcases h1 with rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h | h <;> omega
    · have h1 := hoffM2 (JF d e s₁) hJ1 hJc1 v hv1
      have h2 := hoffM2 (JF d e s₂) hJ2 hJc2 v hv2
      rcases h1 with rfl | rfl | rfl <;>
        rcases h2 with h | h | h <;> omega
  have hmainclass2_disj : ∀ s : ℕ, s < d - 1 →
      ∀ v ∈ seg1main S a u b d e (JF d e s), v ∉ seg1class2 S a u d e := by
    intro s hs v hv1 hv2
    have hJF : JF d e s < d := JF_lt hdpos
    have hne : JF d e s ≠ d - e := JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs
    have h2 := hoffc2 v hv2
    by_cases hJc : JF d e s < d - e + 1
    · have h1 := hoffM1 (JF d e s) hJF hJc v hv1
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h <;> omega
    · have h1 := hoffM2 (JF d e s) hJF hJc v hv1
      rcases h1 with rfl | rfl | rfl <;>
        rcases h2 with h | h | h <;> omega
  -- disjointness within row 2: A-pieces and Pair-pieces over all J (main + char)
  have hAA_disj : ∀ J₁ J₂ : ℕ, J₁ < d → J₂ < d → J₁ ≠ J₂ →
      ∀ v ∈ segA3 S a u d e J₁, v ∉ segA3 S a u d e J₂ := by
    intro J₁ J₂ hJ₁ hJ₂ hne v hv1 hv2
    have h1 := hoffA J₁ hJ₁ v hv1
    have h2 := hoffA J₂ hJ₂ v hv2
    have hkj : kjOf d e J₁ ≠ kjOf d e J₂ := fun h =>
      hne (kjOf_inj hJ₁ hJ₂ he1 hed h)
    rcases h1 with ⟨hc1, h1⟩ | ⟨hc1, h1⟩ <;> rcases h2 with ⟨hc2, h2⟩ | ⟨hc2, h2⟩
    · rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> omega
    · rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h <;> omega
    · rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> omega
    · rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h <;> omega
  have hPP_disj : ∀ J₁ J₂ : ℕ, J₁ < d → J₂ < d → J₁ ≠ J₂ →
      ∀ v ∈ segPair3 S a u b J₁, v ∉ segPair3 S a u b J₂ := by
    intro J₁ J₂ hJ₁ hJ₂ hne v hv1 hv2
    have h1 := hoffPair J₁ hJ₁ v hv1
    have h2 := hoffPair J₂ hJ₂ v hv2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> omega
  have hAP_disj : ∀ J₁ J₂ : ℕ, J₁ < d → J₂ < d →
      ∀ v ∈ segA3 S a u d e J₁, v ∉ segPair3 S a u b J₂ := by
    intro J₁ J₂ hJ₁ hJ₂ v hv1 hv2
    have h1 := hoffA J₁ hJ₁ v hv1
    have h2 := hoffPair J₂ hJ₂ v hv2
    rcases h1 with ⟨hc1, h1⟩ | ⟨hc1, h1⟩ <;>
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with h | h <;> omega
  -- nodup of individual blocks
  have hblockMain_nodup : ∀ J, J < d → (blockMain S a u b d e J).Nodup := by
    intro J hJ
    have hA : ∀ v ∈ segA3 S a u d e J, 2 * S ≤ v ∧ v < 3 * S := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := (posSegB_mem.mp hv)
      have h := omegaOf_lt hSpos (t := posOf S u (kjOf d e J) + S - i) (a := a)
      constructor <;> omega
    have hP : ∀ v ∈ segPair3 S a u b J, 2 * S ≤ v ∧ v < 3 * S := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hv)
      have h := omegaOf_lt hSpos (t := posOf S u (b + J) + i) (a := a)
      constructor <;> omega
    have hM : ∀ v ∈ seg1main S a u b d e J, S ≤ v ∧ v < 2 * S := by
      intro v hv
      unfold seg1main at hv
      by_cases hJc : J < d - e + 1
      · rw [if_pos hJc, posSegB_mem] at hv
        obtain ⟨i, -, rfl⟩ := hv
        have h := omegaOf_lt hSpos (t := posOf S u (a + J) + S - i) (a := a)
        constructor <;> omega
      · rw [if_neg hJc, posSegB_mem] at hv
        obtain ⟨i, -, rfl⟩ := hv
        have h := omegaOf_lt hSpos (t := posOf S u (b + J) + S - i) (a := a)
        constructor <;> omega
    unfold blockMain
    rw [List.nodup_append]
    refine ⟨?_, hseg1main_nodup J, ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, hsegPair3_nodup J, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hsegA3_nodup J, List.nodup_singleton _, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        have h := (hA _ hx).2
        omega
      · intro x hx y hy hxy
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact hAP_disj J J hJ hJ x hx (hxy ▸ hy)
        · subst hx
          have h := (hP _ hy).2
          omega
    · intro x hx y hy hxy
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · have h := (hA _ hx).1
        have h2 := (hM _ hy).2
        omega
      · subst hx
        have h2 := (hM _ hy).2
        omega
      · have h := (hP _ hx).1
        have h2 := (hM _ hy).2
        omega
  have hblockChar_nodup : (blockChar S a u b d e).Nodup := by
    have hA : ∀ v ∈ segA3 S a u d e (d - e), 2 * S ≤ v ∧ v < 3 * S := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := (posSegB_mem.mp hv)
      have h := omegaOf_lt hSpos (t := posOf S u (kjOf d e (d - e)) + S - i) (a := a)
      constructor <;> omega
    have hP : ∀ v ∈ segPair3 S a u b (d - e), 2 * S ≤ v ∧ v < 3 * S := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hv)
      have h := omegaOf_lt hSpos (t := posOf S u (b + (d - e)) + i) (a := a)
      constructor <;> omega
    have hC2 : ∀ v ∈ seg1class2 S a u d e, S ≤ v ∧ v < 2 * S := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hv)
      have h := omegaOf_lt hSpos (t := posOf S u (a + (d - e)) + i) (a := a)
      constructor <;> omega
    unfold blockChar
    rw [List.nodup_append]
    refine ⟨?_, hseg1class2_nodup, ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, hsegPair3_nodup (d - e), ?_⟩
      · rw [List.nodup_append]
        refine ⟨hsegA3_nodup (d - e), List.nodup_singleton _, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        have h := (hA _ hx).2
        omega
      · intro x hx y hy hxy
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact hAP_disj (d - e) (d - e) (by omega) (by omega) x hx (hxy ▸ hy)
        · subst hx
          have h := (hP _ hy).2
          omega
    · intro x hx y hy hxy
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · have h := (hA _ hx).1
        have h2 := (hC2 _ hy).2
        omega
      · subst hx
        have h2 := (hC2 _ hy).2
        omega
      · have h := (hP _ hx).1
        have h2 := (hC2 _ hy).2
        omega
  -- nodup of the phase flatMap by induction
  have hphase_nodup : ∀ m, m ≤ e - 1 →
      ((List.range m).flatMap (fun k => segR S a u (jk k) ++ segG S a Dk k)).Nodup := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ e - 1 := by omega
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      rw [List.nodup_append]
      refine ⟨ih hm', ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hsegR_nodup (jk m), hsegG_nodup m (by omega), fun x hx y hy hxy => by
          have hlt1 : S ≤ x ∧ x < 2 * S := by
            constructor
            · obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hx)
              omega
            · obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hx)
              have h : omegaOf S a (posOf S u (jk m) + i) < S := omegaOf_lt hSpos
              omega
          have hlt2 : x < S := by
            obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp (hxy ▸ hy))
            have h := omegaOf_lt hSpos (t := Dk m + 1 + i) (a := a)
            omega
          omega⟩
      · intro x hx y hy hxy
        rw [← hxy] at hy
        simp only [List.mem_flatMap, List.mem_range] at hx
        obtain ⟨k, hk, hvk⟩ := hx
        have hkm : k + 1 < e := by omega
        simp only [List.mem_append] at hvk hy
        rcases hvk with hvk | hvk
        · rcases hy with hy | hy
          · exact hR_disj k m hkm (by omega) (by omega) x hvk hy
          · have hlt1 : S ≤ x := by
              obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hvk)
              omega
            have hlt2 : x < S := by
              obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hy)
              have h := omegaOf_lt hSpos (t := Dk m + 1 + i) (a := a)
              omega
            omega
        · rcases hy with hy | hy
          · have hlt1 : S ≤ x := by
              obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hy)
              omega
            have hlt2 : x < S := by
              obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hvk)
              have h := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
              omega
            omega
          · have hG1 := hpos_G k hkm x hvk
            have hG2 := hpos_G m (by omega) x hy
            have hmono : Dk (k + 1) ≤ Dk m :=
              hDk_mono (k + 1) m (by omega) (by omega)
            omega
  -- nodup of the main flatMap by induction
  have hmain_nodup : ∀ m, m ≤ d - 1 →
      ((List.range m).flatMap (fun s => blockMain S a u b d e (JF d e s))).Nodup := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ d - 1 := by omega
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      rw [List.nodup_append]
      refine ⟨ih hm', hblockMain_nodup (JF d e m) (JF_lt hdpos), ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨s, hs, hvs⟩ := hx
      have hs' : s < d - 1 := by omega
      have hsm : s ≠ m := by omega
      have hsJ : JF d e s < d := JF_lt hdpos
      have hmJ : JF d e m < d := JF_lt hdpos
      have hJFne : JF d e s ≠ JF d e m := fun h =>
        hsm (JF_inj hdpos hcop_ed (le_of_lt hed) (by omega) (by omega) h)
      -- membership bounds for the four piece kinds
      have hmemB : ∀ (J v : ℕ), v ∈ blockMain S a u b d e J →
          v ∈ segA3 S a u d e J ∨ v = 3 * S + J ∨ v ∈ segPair3 S a u b J ∨
            v ∈ seg1main S a u b d e J := by
        intro J v hv
        unfold blockMain at hv
        simpa only [List.mem_append, List.mem_singleton, or_assoc] using hv
      have hA2 : ∀ (J v : ℕ), v ∈ segA3 S a u d e J → 2 * S ≤ v ∧ v < 3 * S := by
        intro J v hv
        obtain ⟨i, -, rfl⟩ := (posSegB_mem.mp hv)
        have h := omegaOf_lt hSpos (t := posOf S u (kjOf d e J) + S - i) (a := a)
        constructor <;> omega
      have hP2 : ∀ (J v : ℕ), v ∈ segPair3 S a u b J → 2 * S ≤ v ∧ v < 3 * S := by
        intro J v hv
        obtain ⟨i, -, rfl⟩ := (posSeg_mem.mp hv)
        have h := omegaOf_lt hSpos (t := posOf S u (b + J) + i) (a := a)
        constructor <;> omega
      have hM2 : ∀ (J v : ℕ), v ∈ seg1main S a u b d e J → S ≤ v ∧ v < 2 * S := by
        intro J v hv
        unfold seg1main at hv
        by_cases hJc : J < d - e + 1
        · rw [if_pos hJc, posSegB_mem] at hv
          obtain ⟨i, -, rfl⟩ := hv
          have h := omegaOf_lt hSpos (t := posOf S u (a + J) + S - i) (a := a)
          constructor <;> omega
        · rw [if_neg hJc, posSegB_mem] at hv
          obtain ⟨i, -, rfl⟩ := hv
          have h := omegaOf_lt hSpos (t := posOf S u (b + J) + S - i) (a := a)
          constructor <;> omega
      have hmemHy : y ∈ blockMain S a u b d e (JF d e m) := hy
      rcases hmemB (JF d e s) x hvs with hvs | hvs | hvs | hvs <;>
        rcases hmemB (JF d e m) y hmemHy with hy | hy | hy | hy
      · exact hAA_disj (JF d e s) (JF d e m) hsJ hmJ hJFne x hvs (hxy ▸ hy)
      · have h := (hA2 _ _ hvs).2
        omega
      · exact hAP_disj (JF d e s) (JF d e m) hsJ hmJ x hvs (hxy ▸ hy)
      · have h1 := (hA2 _ _ hvs).1
        have h2 := (hM2 _ _ hy).2
        omega
      · subst hvs
        have h := (hA2 _ _ hy).2
        omega
      · subst hvs hy
        have : JF d e s = JF d e m := by omega
        exact hJFne this
      · subst hvs
        have h := (hP2 _ _ hy).2
        omega
      · have h2 := (hM2 _ _ hy).2
        omega
      · exact hAP_disj (JF d e m) (JF d e s) hmJ hsJ y hy (hxy.symm ▸ hvs)
      · have h := (hP2 _ _ hvs).2
        omega
      · exact hPP_disj (JF d e s) (JF d e m) hsJ hmJ hJFne x hvs (hxy ▸ hy)
      · have h1 := (hP2 _ _ hvs).1
        have h2 := (hM2 _ _ hy).2
        omega
      · have h1 := (hM2 _ _ hvs).2
        have h2 := (hA2 _ _ hy).1
        omega
      · have h2 := (hM2 _ _ hvs).2
        omega
      · have h1 := (hM2 _ _ hvs).2
        have h2 := (hP2 _ _ hy).1
        omega
      · exact hmainmain_disj s m hs' (by omega) hsm x hvs (hxy ▸ hy)
  -- full tour nodup
  have hrowlt : ∀ (r start len v : ℕ), v ∈ posSeg S a r start len → r ≤ 2 →
      v < r * S + S := by
    intro r start len v hv _
    obtain ⟨i, -, heq⟩ := posSeg_mem.mp hv
    have h := omegaOf_lt hSpos (t := start + i) (a := a)
    omega
  have hrowBlt : ∀ (r start len v : ℕ), v ∈ posSegB S a r start len → r ≤ 2 →
      v < r * S + S := by
    intro r start len v hv _
    obtain ⟨i, -, heq⟩ := posSegB_mem.mp hv
    have h := omegaOf_lt hSpos (t := start + S - i) (a := a)
    omega
  have hmemB : ∀ (J v : ℕ), v ∈ blockMain S a u b d e J →
      v ∈ segA3 S a u d e J ∨ v = 3 * S + J ∨ v ∈ segPair3 S a u b J ∨
        v ∈ seg1main S a u b d e J := by
    intro J v hv
    unfold blockMain at hv
    simpa only [List.mem_append, List.mem_singleton, or_assoc] using hv
  have hmemBC : ∀ v ∈ blockChar S a u b d e,
      v ∈ segA3 S a u d e (d - e) ∨ v = 3 * S + (d - e) ∨
        v ∈ segPair3 S a u b (d - e) ∨ v ∈ seg1class2 S a u d e := by
    intro v hv
    unfold blockChar at hv
    simpa only [List.mem_append, List.mem_singleton, or_assoc] using hv
  have hrowge : ∀ (r start len v : ℕ), v ∈ posSeg S a r start len → r * S ≤ v := by
    intro r start len v hv
    obtain ⟨i, -, heq⟩ := posSeg_mem.mp hv
    omega
  have hrowBge : ∀ (r start len v : ℕ), v ∈ posSegB S a r start len → r * S ≤ v := by
    intro r start len v hv
    obtain ⟨i, -, heq⟩ := posSegB_mem.mp hv
    omega
  have hMbound : ∀ (J v : ℕ), v ∈ seg1main S a u b d e J → S ≤ v ∧ v < 2 * S := by
    intro J v hv
    unfold seg1main at hv
    by_cases hJc : J < d - e + 1
    · rw [if_pos hJc, posSegB_mem] at hv
      obtain ⟨i, -, heq⟩ := hv
      have h := omegaOf_lt hSpos (t := posOf S u (a + J) + S - i) (a := a)
      constructor <;> omega
    · rw [if_neg hJc, posSegB_mem] at hv
      obtain ⟨i, -, heq⟩ := hv
      have h := omegaOf_lt hSpos (t := posOf S u (b + J) + S - i) (a := a)
      constructor <;> omega
  have htour_nodup : tourVals.Nodup := by
    rw [htour]
    -- step: prefix (W ++ phase) nodup
    have hpre_nodup : (segW S a Dk e ++ (List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k)).Nodup := by
      rw [List.nodup_append]
      refine ⟨hsegW_nodup, hphase_nodup (e - 1) le_rfl, ?_⟩
      intro x hx y hy hxy
      rw [← hxy] at hy
      have hW := (hrow0_disj x hx).1
      simp only [List.mem_flatMap, List.mem_range] at hy
      obtain ⟨k, hk, hvk⟩ := hy
      simp only [List.mem_append] at hvk
      rcases hvk with hvk | hvk
      · have hlt1 : S ≤ x := by
          obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
          omega
        have hlt2 : x < S := by
          have hrow0 : x ∈ segW S a Dk e := hx
          unfold segW at hrow0
          obtain ⟨i, -, heq⟩ := posSeg_mem.mp hrow0
          have h : omegaOf S a (Dk (e - 1) + 1 + i) < S := omegaOf_lt hSpos
          omega
        omega
      · exact hW k (by omega) hvk
    have hpre2_nodup : (segW S a Dk e ++ (List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k) ++ seg1class4 S a u d e).Nodup := by
      rw [List.nodup_append]
      refine ⟨hpre_nodup, hseg1class4_nodup, ?_⟩
      intro x hx y hy hxy
      rw [← hxy] at hy
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · have hlt2 : x < S := by
          have hrow0 : x ∈ segW S a Dk e := hx
          unfold segW at hrow0
          obtain ⟨i, -, heq⟩ := posSeg_mem.mp hrow0
          have hω : omegaOf S a (Dk (e - 1) + 1 + i) < S := omegaOf_lt hSpos
          omega
        have hlt1 : S ≤ x := by
          obtain ⟨i, -, heq⟩ := (posSegB_mem.mp hy)
          omega
        omega
      · simp only [List.mem_flatMap, List.mem_range] at hx
        obtain ⟨k, hk, hvk⟩ := hx
        simp only [List.mem_append] at hvk
        rcases hvk with hvk | hvk
        · exact hRclass4_disj k (by omega) x hvk hy
        · have hlt1 : S ≤ x := by
            obtain ⟨i, -, heq⟩ := (posSegB_mem.mp hy)
            omega
          have hlt2 : x < S := by
            obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
            have h := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
            omega
          omega
    have hpre3_nodup : (segW S a Dk e ++ (List.range (e - 1)).flatMap
        (fun k => segR S a u (jk k) ++ segG S a Dk k) ++ seg1class4 S a u d e ++
        (List.range (d - 1)).flatMap (fun s => blockMain S a u b d e (JF d e s))).Nodup := by
      rw [List.nodup_append]
      refine ⟨hpre2_nodup, hmain_nodup (d - 1) le_rfl, ?_⟩
      intro x hx y hy hxy
      rw [← hxy] at hy
      have hx3 : x ∈ segW S a Dk e ∨
          x ∈ (List.range (e - 1)).flatMap (fun k => segR S a u (jk k) ++ segG S a Dk k) ∨
          x ∈ seg1class4 S a u d e := by
        simpa only [List.mem_append, or_assoc] using hx
      simp only [List.mem_flatMap, List.mem_range] at hy
      obtain ⟨s, hs, hvs⟩ := hy
      have hs' : s < d - 1 := by omega
      have hsJ : JF d e s < d := JF_lt hdpos
      rcases hx3 with hx | hx | hx <;>
        rcases hmemB (JF d e s) x hvs with hvs | hvs | hvs | hvs
      · have hge : 2 * S ≤ x := hrowBge 2 _ _ x hvs
        have hlt : x < S := by
          have h := hrowlt 0 _ _ x hx (by omega)
          omega
        omega
      · have hlt : x < S := by
          have h := hrowlt 0 _ _ x hx (by omega)
          omega
        omega
      · have hge : 2 * S ≤ x := hrowge 2 _ _ x hvs
        have hlt : x < S := by
          have h := hrowlt 0 _ _ x hx (by omega)
          omega
        omega
      · have h1 := (hMbound _ _ hvs).1
        have hlt : x < S := by
          have h := hrowlt 0 _ _ x hx (by omega)
          omega
        omega
      · simp only [List.mem_flatMap, List.mem_range] at hx
        obtain ⟨k, hk, hvk⟩ := hx
        have hkm : k + 1 < e := by omega
        have hge : 2 * S ≤ x := hrowBge 2 _ _ x hvs
        simp only [List.mem_append] at hvk
        rcases hvk with hvk | hvk
        · have h := hrowlt 1 _ _ x hvk (by omega)
          omega
        · have hlt : x < S := by
            obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
            have h2 := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
            omega
          omega
      · simp only [List.mem_flatMap, List.mem_range] at hx
        obtain ⟨k, hk, hvk⟩ := hx
        have hkm : k + 1 < e := by omega
        simp only [List.mem_append] at hvk
        rcases hvk with hvk | hvk
        · have h := hrowlt 1 _ _ x hvk (by omega)
          omega
        · have h2 : x < S := by
            obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
            have h3 := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
            omega
          omega
      · simp only [List.mem_flatMap, List.mem_range] at hx
        obtain ⟨k, hk, hvk⟩ := hx
        have hkm : k + 1 < e := by omega
        have hge : 2 * S ≤ x := hrowge 2 _ _ x hvs
        simp only [List.mem_append] at hvk
        rcases hvk with hvk | hvk
        · have h := hrowlt 1 _ _ x hvk (by omega)
          omega
        · have hlt : x < S := by
            obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
            have h2 := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
            omega
          omega
      · simp only [List.mem_flatMap, List.mem_range] at hx
        obtain ⟨k, hk, hvk⟩ := hx
        have hkm : k + 1 < e := by omega
        simp only [List.mem_append] at hvk
        rcases hvk with hvk | hvk
        · exact hRmain_disj k hkm s hs' x hvk hvs
        · have hlt : x < S := by
            obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
            have h2 := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
            omega
          have h1 := (hMbound _ _ hvs).1
          omega
      · have hge : 2 * S ≤ x := hrowBge 2 _ _ x hvs
        have hlt : x < 2 * S := by
          have h := hrowBlt 1 _ _ x hx (by omega)
          omega
        omega
      · have hlt : x < 2 * S := by
          have h := hrowBlt 1 _ _ x hx (by omega)
          omega
        omega
      · have hge : 2 * S ≤ x := hrowge 2 _ _ x hvs
        have hlt : x < 2 * S := by
          have h := hrowBlt 1 _ _ x hx (by omega)
          omega
        omega
      · exact hc4main_disj s hs' x hx hvs
    rw [List.nodup_append]
    refine ⟨hpre3_nodup, hblockChar_nodup, ?_⟩
    intro x hx y hy hxy
    rw [← hxy] at hy
    simp only [List.mem_append] at hx
    have hx4 : x ∈ segW S a Dk e ∨
        x ∈ (List.range (e - 1)).flatMap (fun k => segR S a u (jk k) ++ segG S a Dk k) ∨
        x ∈ seg1class4 S a u d e ∨
        x ∈ (List.range (d - 1)).flatMap (fun s => blockMain S a u b d e (JF d e s)) := by
      simpa only [List.mem_append, or_assoc] using hx
    rcases hx4 with hx | hx | hx | hx <;>
      rcases hmemBC x hy with hy | hy | hy | hy
    · have hge : 2 * S ≤ x := hrowBge 2 _ _ x hy
      have hlt : x < S := by
        have h := hrowlt 0 _ _ x hx (by omega)
        omega
      omega
    · have hlt : x < S := by
        have h := hrowlt 0 _ _ x hx (by omega)
        omega
      omega
    · have hge : 2 * S ≤ x := hrowge 2 _ _ x hy
      have hlt : x < S := by
        have h := hrowlt 0 _ _ x hx (by omega)
        omega
      omega
    · have hge : S ≤ x := by have h := hrowge 1 _ _ x hy; omega
      have hlt : x < S := by
        have h := hrowlt 0 _ _ x hx (by omega)
        omega
      omega
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨k, hk, hvk⟩ := hx
      have hkm : k + 1 < e := by omega
      have hge : 2 * S ≤ x := hrowBge 2 _ _ x hy
      simp only [List.mem_append] at hvk
      rcases hvk with hvk | hvk
      · have h := hrowlt 1 _ _ x hvk (by omega)
        omega
      · have hlt : x < S := by
          obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
          have h2 := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
          omega
        omega
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨k, hk, hvk⟩ := hx
      have hkm : k + 1 < e := by omega
      simp only [List.mem_append] at hvk
      rcases hvk with hvk | hvk
      · have h := hrowlt 1 _ _ x hvk (by omega)
        omega
      · have h := hrowge 0 _ _ x hvk
        have h2 : x < S := by
          have h3 := hrowlt 0 _ _ x hvk (by omega)
          omega
        omega
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨k, hk, hvk⟩ := hx
      have hkm : k + 1 < e := by omega
      have hge : 2 * S ≤ x := hrowge 2 _ _ x hy
      simp only [List.mem_append] at hvk
      rcases hvk with hvk | hvk
      · have h := hrowlt 1 _ _ x hvk (by omega)
        omega
      · have hlt : x < S := by
          obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
          have h2 := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
          omega
        omega
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨k, hk, hvk⟩ := hx
      have hkm : k + 1 < e := by omega
      simp only [List.mem_append] at hvk
      rcases hvk with hvk | hvk
      · exact hRclass2_disj k hkm x hvk hy
      · have hlt : x < S := by
          obtain ⟨i, -, heq⟩ := (posSeg_mem.mp hvk)
          have h2 := omegaOf_lt hSpos (t := Dk k + 1 + i) (a := a)
          omega
        have hge : S ≤ x := by have h := hrowge 1 _ _ x hy; omega
        omega
    · have hge : 2 * S ≤ x := hrowBge 2 _ _ x hy
      have hlt : x < 2 * S := by
        have h := hrowBlt 1 _ _ x hx (by omega)
        omega
      omega
    · have h := hrowBlt 1 _ _ x hx (by omega)
      omega
    · have hge : 2 * S ≤ x := hrowge 2 _ _ x hy
      have hlt : x < 2 * S := by
        have h := hrowBlt 1 _ _ x hx (by omega)
        omega
      omega
    · exact hc4class2_disj x hx hy
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨s, hs, hvs⟩ := hx
      have hs' : s < d - 1 := by omega
      have hsJ : JF d e s < d := JF_lt hdpos
      have hnechar : JF d e s ≠ d - e :=
        JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs'
      rcases hmemB (JF d e s) x hvs with hvs | hvs | hvs | hvs
      · exact hAA_disj (JF d e s) (d - e) hsJ (by omega) hnechar x hvs hy
      · have h := hrowBlt 2 _ _ x hy (by omega)
        omega
      · exact hAP_disj (d - e) (JF d e s) (by omega) hsJ x hy hvs
      · have hge : 2 * S ≤ x := hrowBge 2 _ _ x hy
        have h := (hMbound _ _ hvs).2
        omega
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨s, hs, hvs⟩ := hx
      have hs' : s < d - 1 := by omega
      have hsJ : JF d e s < d := JF_lt hdpos
      have hnechar : JF d e s ≠ d - e :=
        JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs'
      rcases hmemB (JF d e s) x hvs with hvs | hvs | hvs | hvs
      · have h := hrowBlt 2 _ _ x hvs (by omega)
        omega
      · exact hnechar (by omega)
      · have hge : 2 * S ≤ x := by omega
        have h := hrowlt 2 _ _ x hvs (by omega)
        omega
      · have h := (hMbound _ _ hvs).2
        omega
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨s, hs, hvs⟩ := hx
      have hs' : s < d - 1 := by omega
      have hsJ : JF d e s < d := JF_lt hdpos
      have hnechar : JF d e s ≠ d - e :=
        JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs'
      rcases hmemB (JF d e s) x hvs with hvs | hvs | hvs | hvs
      · exact hAP_disj (JF d e s) (d - e) hsJ (by omega) x hvs hy
      · have hge : 2 * S ≤ x := by omega
        have h := hrowlt 2 _ _ x hy (by omega)
        omega
      · exact hPP_disj (JF d e s) (d - e) hsJ (by omega) hnechar x hvs hy
      · have hge : 2 * S ≤ x := hrowge 2 _ _ x hy
        have h := (hMbound _ _ hvs).2
        omega
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨s, hs, hvs⟩ := hx
      have hs' : s < d - 1 := by omega
      have hsJ : JF d e s < d := JF_lt hdpos
      have hnechar : JF d e s ≠ d - e :=
        JF_ne_char hdpos hcop_ed (le_of_lt hed) hed he1 hs'
      rcases hmemB (JF d e s) x hvs with hvs | hvs | hvs | hvs
      · have hge : 2 * S ≤ x := hrowBge 2 _ _ x hvs
        have h := hrowlt 1 _ _ x hy (by omega)
        omega
      · have hge : 3 * S ≤ x := by omega
        have h := hrowlt 1 _ _ x hy (by omega)
        omega
      · have hge : 2 * S ≤ x := hrowge 2 _ _ x hvs
        have h := hrowlt 1 _ _ x hy (by omega)
        omega
      · exact hmainclass2_disj s hs' x hvs hy
  -- tour head / getLast / nonempty for assembly
  have htour_head : tourVals.head? = some (omegaOf S a (Dk (e - 1) + 1)) := by
    rw [htour, List.head?_append]
    simp [hsegW_ne, hsegW_head]
  have htour_getLast : tourVals.getLast? = some (S + 2 * d) := by
    rw [htour]
    rw [List.getLast?_append_of_ne_nil _ hblockChar_ne]
    exact hblockChar_last
  have htour_ne : tourVals ≠ [] := by
    intro hempty
    rw [hempty] at htour_head
    simp at htour_head
  have hclose_val : valRel2 a b (S + 2 * d) (omegaOf S a (Dk (e - 1) + 1)) := by
    have h1 : ∀ x ∈ (seg1class2 S a u d e).getLast?,
        ∀ y ∈ (segW S a Dk e).head?, valRel2 a b x y := hjc2_W
    have hx : (S + 2 * d) ∈ (seg1class2 S a u d e).getLast? := by
      rw [hseg1class2_last]; simp
    have hy : (omegaOf S a (Dk (e - 1) + 1)) ∈ (segW S a Dk e).head? := by
      rw [hsegW_head]; simp
    exact h1 _ hx _ hy
  -- assembly
  set tourList : List (Fin (3 * S + d)) :=
    tourVals.pmap (fun x hv => (⟨x, hv⟩ : Fin (3 * S + d))) (fun x hv => htour_bound x hv) with hlist
  have hne_list : tourList ≠ [] := by
    intro hempty
    have hlen := congrArg List.length hempty
    simp only [hlist, List.length_pmap, List.length_nil] at hlen
    have h2 : tourVals.length = 3 * S + d := htour_length
    rw [h2] at hlen
    omega
  have hchain_list : tourList.IsChain (piGraph a b (3 * S + d)).Adj :=
    chain_pmap_fin_gen2 (by omega) hab htour_chain htour_bound
  have hclose_list : (piGraph a b (3 * S + d)).Adj (tourList.getLast hne_list)
      (tourList.head hne_list) := by
    have h1 := getLast_pmap_fin_val_gen tourVals htour_bound htour_ne hne_list
    have h2 := head_pmap_fin_val_gen tourVals htour_bound htour_ne hne_list
    have hgl : tourVals.getLast htour_ne = S + 2 * d := by
      have h1' := List.getLast?_eq_some_getLast htour_ne
      rw [htour_getLast] at h1'
      exact Option.some.inj h1'.symm
    have hhd : tourVals.head htour_ne = omegaOf S a (Dk (e - 1) + 1) := by
      have h2' := List.head?_eq_some_head htour_ne
      rw [htour_head] at h2'
      exact Option.some.inj h2'.symm
    rw [hgl] at h1
    rw [hhd] at h2
    refine adj_of_valRel2_gen ?_ ?_
    · show valRel2 a b (tourList.getLast hne_list).val (tourList.head hne_list).val
      rw [h1, h2]
      exact hclose_val
    · rw [h1, h2]
      intro heq
      have hlt : omegaOf S a (Dk (e - 1) + 1) < S := omegaOf_lt hSpos
      have hSeq2 : S = a + b := rfl
      omega
  have hnodup_list : tourList.Nodup := nodup_pmap_fin_gen htour_nodup htour_bound
  have hlen_list : tourList.length = 3 * S + d := by
    rw [hlist, List.length_pmap]
    exact htour_length
  have hfin_eq : (3 : ℕ) * (a + b) + (b - a) = 3 * S + d := by omega
  rw [hfin_eq]
  exact ⟨_, isTour_of_listCycle hne_list hchain_list hclose_list hnodup_list hlen_list
    (by omega)⟩

theorem muDiv_le_alpha3 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) (hα : b / (b - a) = 3) :
    muDiv a b ≤ ((3 * (a + b) + (b - a) : ℕ) : WithTop ℕ) := by
  obtain ⟨E, hE⟩ := exists_tour_alpha3 a b hab hb2 hcop hd hα
  refine muDiv_le_of_tour (n := 3 * (a + b) + (b - a)) (E := E) (by omega) ?_ hE
  intro hdvd
  have hdvd2 : (a + b) ∣ 3 * (a + b) := Dvd.intro 3 (by ring)
  have hsub := Nat.dvd_sub hdvd hdvd2
  have h3 : 3 * (a + b) + (b - a) - 3 * (a + b) = b - a := by omega
  rw [h3] at hsub
  have hle := Nat.le_of_dvd (by omega : 0 < b - a) hsub
  have hlt : b - a < a + b := by omega
  omega


end Leaper
