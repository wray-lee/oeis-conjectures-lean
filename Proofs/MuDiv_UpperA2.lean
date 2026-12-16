import Proofs.MuDiv_UpperSeg
import Proofs.MuDiv_Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Upper bound for `muDiv a b` when `α = b/(b-a) = 2`: Hamiltonian cycle at `n = 2S+d`

Construction (Scheme P, paper proof-U): `S = a+b`, `d = b-a`, `n* = 2S+d`.
With `u` inverse of `a` modulo `S` and `pos x = x*u % S`, breakpoints
`D_j = pos (a+j)` (`j<d`) split each of the two rows into `d` segments.
Blocks follow the cyclic order of the `D_j`; each block is
"row0 segment, Pair segment, `p_j`, A segment" (see proof-U Sec. 3).
We build the explicit vertex sequence in pos coordinates, prove it is a
permutation of `[0,n*)` with consecutive differences in `{a,b}`, then feed
`isTour_of_listCycle`. Offsets are `ω x = x*a % S` (inverse of `pos`).
-/

namespace Leaper

/-! ## Generic valRel2: difference `a` or `b` -/

def valRel2 (a b x y : ℕ) : Prop :=
  x + a = y ∨ y + a = x ∨ x + b = y ∨ y + b = x

theorem adj_of_valRel2_gen {a b n : ℕ} {x y : Fin n} (h : valRel2 a b x.val y.val)
    (hne : x.val ≠ y.val) : (piGraph a b n).Adj x y := by
  rw [piGraph_adj]
  exact ⟨fun he => hne (by rw [he]), h⟩

theorem chain_append2 {l₁ l₂ : List ℕ} {a b : ℕ}
    (h₁ : l₁.IsChain (valRel2 a b)) (h₂ : l₂.IsChain (valRel2 a b))
    (hj : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, valRel2 a b x y) :
    (l₁ ++ l₂).IsChain (valRel2 a b) :=
  List.IsChain.append h₁ h₂ hj

theorem chain_pmap_fin_gen2 {a b n : ℕ} (ha1 : 1 ≤ a) (hab : a < b) {l : List ℕ}
    (hchain : l.IsChain (valRel2 a b)) (h : ∀ v ∈ l, v < n) :
    (l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h).IsChain (piGraph a b n).Adj := by
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro i hi
  rw [List.length_pmap] at hi
  have hrel := hchain i hi
  have hmem1 : (l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h)[i]'(by
      rw [List.length_pmap]; exact by omega) =
      ⟨l[i]'(by omega), h _ (List.getElem_mem (by omega))⟩ := by
    rw [List.getElem_pmap]
  have hmem2 : (l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h)[i + 1]'(by
      rw [List.length_pmap]; exact by omega) =
      ⟨l[i + 1]'(by omega), h _ (List.getElem_mem (by omega))⟩ := by
    rw [List.getElem_pmap]
  rw [hmem1, hmem2]
  have hne : (⟨l[i]'(by omega), h _ (List.getElem_mem (by omega))⟩ : Fin n) ≠
      ⟨l[i + 1]'(by omega), h _ (List.getElem_mem (by omega))⟩ := by
    intro hcon
    have heq : l[i]'(by omega) = l[i + 1]'(by omega) := congrArg Fin.val hcon
    have hpos : 0 < a := ha1
    obtain hh | hh | hh | hh := hrel
    · have h1 : l[i]'(by omega) < l[i + 1]'(by omega) := by
        have ht : l[i]'(by omega) < l[i]'(by omega) + a :=
          Nat.lt_add_of_pos_right ha1
        rwa [hh] at ht
      exact absurd heq (Nat.ne_of_lt h1)
    · have h1 : l[i + 1]'(by omega) < l[i]'(by omega) := by
        have ht : l[i + 1]'(by omega) < l[i + 1]'(by omega) + a :=
          Nat.lt_add_of_pos_right ha1
        rwa [hh] at ht
      exact absurd heq.symm (Nat.ne_of_lt h1)
    · have h1 : l[i]'(by omega) < l[i + 1]'(by omega) := by
        have ht : l[i]'(by omega) < l[i]'(by omega) + b :=
          Nat.lt_add_of_pos_right (by have : 0 < a := ha1; omega)
        rwa [hh] at ht
      exact absurd heq (Nat.ne_of_lt h1)
    · have h1 : l[i + 1]'(by omega) < l[i]'(by omega) := by
        have ht : l[i + 1]'(by omega) < l[i + 1]'(by omega) + b :=
          Nat.lt_add_of_pos_right (by have : 0 < a := ha1; omega)
        rwa [hh] at ht
      exact absurd heq.symm (Nat.ne_of_lt h1)
  exact adj_of_valRel2_gen hrel (fun hcon => hne (Fin.ext hcon))

/-! ## Arithmetic setup: `α = 2` facts -/

/-- `α = 2` unfolding: from `b/(b-a) = 2`, `b < 2a`, `a<b`, get `d ≤ a < 2d`. -/
theorem alpha2_facts {a b : ℕ} (hab : a < b) (hb2 : b < 2 * a) (hd : 2 ≤ b - a)
    (hα : b / (b - a) = 2) : b - a ≤ a ∧ a < 2 * (b - a) := by
  set d := b - a with hd_def
  have hdpos : 0 < d := by omega
  have h1 : 2 * d ≤ b := by
    have h := Nat.div_mul_le_self b d
    rw [hα] at h
    omega
  have h2 : b < 3 * d := by
    have hmk : b % d < d := Nat.mod_lt _ hdpos
    have hdecomp : b = d * (b / d) + b % d := (Nat.div_add_mod b d).symm
    rw [hα] at hdecomp
    omega
  constructor <;> omega

theorem coprime_add {a b : ℕ} (hcop : Nat.Coprime a b) : Nat.Coprime a (a + b) := by
  have h1 : Nat.Coprime a (a + b) = Nat.Coprime a b := by
    rw [show a + b = b + a from by ring]
    exact propext (Nat.coprime_add_self_right)
  rw [h1]; exact hcop

theorem exists_pos_inv {a S : ℕ} (hS : 0 < S) (hcopAS : Nat.Coprime a S) :
    ∃ u : ℕ, u * a % S = 1 % S ∧ u < S ∧ ∀ x y : ℕ, x * u ≡ y * u [MOD S] → x ≡ y [MOD S] := by
  haveI : NeZero S := ⟨by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ZMod S) * a = 1 := by
    set hu := ZMod.unitOfCoprime a hcopAS with hhu
    refine ⟨(hu⁻¹ : (ZMod S)ˣ).val.val, ?_⟩
    rw [ZMod.natCast_zmod_val]
    have hcoe : (hu : ZMod S) = (a : ZMod S) := by
      rw [hhu]; exact ZMod.coe_unitOfCoprime a hcopAS
    rw [← hcoe]
    exact Units.inv_mul _
  refine ⟨v % S, ?_, ?_, ?_⟩
  · have h1 : ((v % S : ℕ) : ZMod S) * a = 1 := by
      rw [ZMod.natCast_mod]; exact hv
    have h2 := (ZMod.natCast_eq_natCast_iff' ((v % S) * a) 1 S).mp (by
      simpa [Nat.cast_mul] using h1)
    simpa using h2
  · exact Nat.mod_lt _ hS
  · intro x y hxy
    have h1 : (x : ZMod S) * a * ((v % S : ℕ) : ZMod S) =
        (y : ZMod S) * a * ((v % S : ℕ) : ZMod S) := by
      have h3 : (x : ZMod S) * ((v % S : ℕ) : ZMod S) =
          (y : ZMod S) * ((v % S : ℕ) : ZMod S) := by
        have h4 := (ZMod.natCast_eq_natCast_iff' (x * (v % S)) (y * (v % S)) S).mpr hxy
        simpa [Nat.cast_mul] using h4
      calc (x : ZMod S) * a * ((v % S : ℕ) : ZMod S)
          = (x : ZMod S) * ((v % S : ℕ) : ZMod S) * a := by ring
        _ = (y : ZMod S) * ((v % S : ℕ) : ZMod S) * a := by rw [h3]
        _ = (y : ZMod S) * a * ((v % S : ℕ) : ZMod S) := by ring
    have h5 : ((v % S : ℕ) : ZMod S) * a = 1 := by
      rw [ZMod.natCast_mod]; exact hv
    have h7 : (x : ZMod S) = (y : ZMod S) := by
      calc (x : ZMod S) = (x : ZMod S) * (((v % S : ℕ) : ZMod S) * a) := by rw [h5, mul_one]
        _ = ((x : ZMod S) * a) * ((v % S : ℕ) : ZMod S) := by ring
        _ = ((y : ZMod S) * a) * ((v % S : ℕ) : ZMod S) := h1
        _ = (y : ZMod S) := by
          have hh : (y : ZMod S) * a * ((v % S : ℕ) : ZMod S) =
              (y : ZMod S) * (((v % S : ℕ) : ZMod S) * a) := by ring
          rw [hh, h5, mul_one]
    exact (ZMod.natCast_eq_natCast_iff' x y S).mp h7

/-! ## pos / ω coordinates -/

/-- `pos x = x*u % S`. -/
def posOf (S u x : ℕ) : ℕ := x * u % S

/-- `ω t = t*a % S` (inverse of `pos`). -/
def omegaOf (S a t : ℕ) : ℕ := t * a % S

theorem omegaOf_lt {S a t : ℕ} (hS : 0 < S) : omegaOf S a t < S :=
  Nat.mod_lt _ hS

theorem posOf_lt {S u x : ℕ} (hS : 0 < S) : posOf S u x < S :=
  Nat.mod_lt _ hS

/-- `ω (pos x) ≡ x [MOD S]`. -/
theorem omegaOf_posOf_modeq {S a u x : ℕ} (hua : u * a ≡ 1 [MOD S]) :
    omegaOf S a (posOf S u x) ≡ x [MOD S] := by
  have h1 : (x * u % S) * a ≡ x * (u * a) [MOD S] := by
    calc (x * u % S) * a ≡ x * u * a [MOD S] :=
          Nat.ModEq.mul_right a (Nat.mod_modEq _ _)
      _ = x * (u * a) := by ring
  have h3 : x * (u * a) ≡ x [MOD S] := by
    calc x * (u * a) ≡ x * 1 [MOD S] := Nat.ModEq.mul_left x hua
      _ = x := by simp
  have h4 : omegaOf S a (posOf S u x) = (x * u % S) * a % S := rfl
  rw [h4]
  exact (Nat.mod_modEq _ _).trans (h1.trans h3)

/-- `pos (ω t) ≡ t [MOD S]`. -/
theorem posOf_omegaOf_modeq {S a u t : ℕ} (hua : u * a ≡ 1 [MOD S]) :
    posOf S u (omegaOf S a t) ≡ t [MOD S] := by
  have h1 : (t * a % S) * u ≡ t * (u * a) [MOD S] := by
    calc (t * a % S) * u ≡ t * a * u [MOD S] :=
          Nat.ModEq.mul_right u (Nat.mod_modEq _ _)
      _ = t * (u * a) := by ring
  have h3 : t * (u * a) ≡ t [MOD S] := by
    calc t * (u * a) ≡ t * 1 [MOD S] := Nat.ModEq.mul_left t hua
      _ = t := by simp
  have h4 : posOf S u (omegaOf S a t) = (t * a % S) * u % S := rfl
  rw [h4]
  exact (Nat.mod_modEq _ _).trans (h1.trans h3)

theorem posOf_omegaOf_eq {S a u t : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S]) (ht : t < S) :
    posOf S u (omegaOf S a t) = t := by
  have h := posOf_omegaOf_modeq (S := S) (a := a) (u := u) (t := t) hua
  have hlt1 : posOf S u (omegaOf S a t) < S := posOf_lt hS
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt ht] at h
  exact h

theorem omegaOf_posOf_eq {S a u x : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S]) (hx : x < S) :
    omegaOf S a (posOf S u x) = x := by
  have h := omegaOf_posOf_modeq (S := S) (a := a) (u := u) (x := x) hua
  have hlt1 : omegaOf S a (posOf S u x) < S := omegaOf_lt hS
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hx] at h
  exact h

theorem posOf_add_a {S a u x : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S]) (hx : x < S) :
    posOf S u ((x + a) % S) = (posOf S u x + 1) % S := by
  have h1 : posOf S u ((x + a) % S) ≡ ((posOf S u x) + 1) [MOD S] := by
    have step1 : ((x + a) % S) * u ≡ (x * u % S) + 1 [MOD S] := by
      calc ((x + a) % S) * u ≡ (x + a) * u [MOD S] :=
            Nat.ModEq.mul_right u (Nat.mod_modEq _ _)
        _ = x * u + a * u := by ring
        _ = x * u + u * a := by rw [Nat.mul_comm a u]
        _ ≡ x * u + 1 [MOD S] := Nat.ModEq.add_left _ hua
        _ ≡ (x * u % S) + 1 [MOD S] :=
            (Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)).symm
    have step2 : posOf S u ((x + a) % S) ≡ ((x + a) % S) * u [MOD S] := by
      have e : ((x + a) % S) * u % S ≡ ((x + a) % S) * u [MOD S] :=
        Nat.mod_modEq ((x + a) % S * u) S
      exact e
    have step3 : posOf S u x + 1 ≡ (x * u % S) + 1 [MOD S] := by
      unfold posOf
      exact Nat.ModEq.refl _
    exact step2.trans (step1.trans step3.symm)
  have hlt1 : posOf S u ((x + a) % S) < S := posOf_lt hS
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1] at h1
  exact h1

/-! ## Breakpoints, gaps, segments -/

/-- Breakpoint `D_j = pos (a+j)`. -/
def bpOf (S a u j : ℕ) : ℕ := (a + j) * u % S

theorem bpOf_lt {S a u j : ℕ} (hS : 0 < S) : bpOf S a u j < S :=
  Nat.mod_lt _ hS

/-- Cumulative bp: `C_k = D_k` for `k<d`, `C_d = D_{d-1}+S` extended. -/
def cumBp (S a u d k : ℕ) : ℕ :=
  if k ≤ d - 1 then bpOf S a u k else bpOf S a u (d - 1) + S

/-- Gap: distance from `D_{k-1}` to `D_k` along the cycle, `k ∈ [0,d)`. -/
def gapOf (S a u d k : ℕ) : ℕ :=
  if k = 0 then (bpOf S a u 0 + S) - bpOf S a u (d - 1) else bpOf S a u k - bpOf S a u (k - 1)

theorem gapOf_eq_cum_sub {S a u d k : ℕ} (hk : k < d) :
    gapOf S a u d k = cumBp S a u d k - cumBp S a u d (k - 1) ∨ k = 0 ∧ gapOf S a u d k = (bpOf S a u 0 + S) - bpOf S a u (d - 1) := by
  unfold gapOf cumBp
  by_cases hk0 : k = 0
  · subst hk0
    right
    simp
  · left
    have hk1 : k ≤ d - 1 := by omega
    have hk2 : k - 1 ≤ d - 1 := by omega
    simp [hk0, hk1, hk2]

/-- Telescoping sum of gaps over `[0,d)` equals `S`. -/
theorem sum_gapOf {S a u d : ℕ} (hS : 0 < S) (hdpos : 0 < d)
    (hmono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ < d → bpOf S a u k₁ ≤ bpOf S a u k₂) :
    ((List.range d).map (fun k => gapOf S a u d k)).sum = S := by
  set D := bpOf S a u with hD
  have htel : ∀ m : ℕ, m ≤ d →
      ((List.range m).map (fun k => if k = 0 then (D 0 + S) - D (d - 1) else D k - D (k - 1))).sum =
        if m = 0 then 0
        else if m < d then ((D 0 + S) - D (d - 1)) + (D (m - 1) - D 0)
        else S := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ d := by omega
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [List.range_zero, List.map_nil, List.sum_nil, zero_add, if_true]
        by_cases hd1 : d = 1
        · subst hd1
          simp [hS]
        · have hne : ¬ (0 + 1 : ℕ) = 0 := by omega
          have hlt : (0 + 1 : ℕ) < d ∨ (0 + 1 : ℕ) = d := by omega
          rw [if_neg hne]
          rcases hlt with hlt | heq
          · rw [if_pos hlt]
            have h1 : (0 + 1 : ℕ) - 1 = 0 := by omega
            rw [h1]
            simp
          · rw [if_neg (by omega : ¬ (0 + 1 : ℕ) < d)]
            have hle0 : D 0 ≤ D (d - 1) := hmono 0 (d - 1) (by omega) (by omega)
            have hltS : D (d - 1) < S := bpOf_lt hS
            omega
      · have ih' := ih hm'
        rw [ih']
        have hstep : (if m = 0 then (D 0 + S) - D (d - 1) else D m - D (m - 1)) = D m - D (m - 1) := by
          simp [hm0]
        rw [hstep]
        by_cases hm_d : m + 1 = d
        · have hmd : m < d := by omega
          have hne : ¬ m = 0 := hm0
          have hltm : m < d := hmd
          rw [if_neg hne, if_pos hltm]
          have hne2 : ¬ m + 1 = 0 := by omega
          rw [if_neg hne2, if_neg (by omega : ¬ m + 1 < d)]
          have hle : D (m - 1) ≤ D m := hmono (m - 1) m (by omega) hmd
          have hle0 : D 0 ≤ D (d - 1) := hmono 0 (d - 1) (by omega) (by omega)
          have hltS : D (d - 1) < S := bpOf_lt hS
          have hdm1 : D m = D (d - 1) := by
            have : m = d - 1 := by omega
            rw [this]
          have h1 : D 0 ≤ D (m - 1) := hmono 0 (m - 1) (by omega) (by omega)
          omega
        · have hmd : m < d := by omega
          have hne : ¬ m = 0 := hm0
          have hltm : m < d := hmd
          rw [if_neg hne, if_pos hltm]
          have hne2 : ¬ m + 1 = 0 := by omega
          rw [if_neg hne2, if_pos (by omega : m + 1 < d)]
          have hle : D (m - 1) ≤ D m := hmono (m - 1) m (by omega) hmd
          have hle0 : D 0 ≤ D (m - 1) := hmono 0 (m - 1) (by omega) (by omega)
          have h1 : m + 1 - 1 = m := by omega
          rw [h1]
          have h2 : D 0 ≤ D m := hmono 0 m (by omega) (by omega)
          omega
  have h := htel d le_rfl
  rw [if_neg (by omega : ¬ d = 0), if_neg (by omega : ¬ d < d)] at h
  have hmap : ((List.range d).map (fun k => gapOf S a u d k)) =
      ((List.range d).map (fun k => if k = 0 then (D 0 + S) - D (d - 1)
        else D k - D (k - 1))) := by
    apply List.map_congr_left
    intro k hk
    simp only [List.mem_range] at hk
    unfold gapOf
    by_cases hk0 : k = 0 <;> simp [hk0, hD]
  rw [hmap, h]

/-- `D_j = pos (a+j)` specialized. -/
theorem bpOf_eq_pos {S a u j : ℕ} (hS : 0 < S) (haj : a + j < S) :
    bpOf S a u j = posOf S u (a + j) := rfl

theorem posOf_a_add {S a u j : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S])
    (hinj : ∀ x y : ℕ, x * u ≡ y * u [MOD S] → x ≡ y [MOD S]) (hj : j < S) (haj : a + j < S) :
    posOf S u (a + j) = (1 + j * u) % S := by
  have h1 : (a + j) * u ≡ 1 + j * u [MOD S] := by
    calc (a + j) * u = j * u + a * u := by ring
      _ ≡ j * u + u * a [MOD S] := by rw [Nat.mul_comm a u]
      _ ≡ j * u + 1 [MOD S] := Nat.ModEq.add_left _ hua
      _ = 1 + j * u := by ring
  rw [Nat.ModEq] at h1
  exact h1

theorem bpOf_inj {S a u : ℕ} (hS : 0 < S) (hua : u * a ≡ 1 [MOD S])
    (hinj : ∀ x y : ℕ, x * u ≡ y * u [MOD S] → x ≡ y [MOD S])
    {j₁ j₂ : ℕ} (hj₁ : a + j₁ < S) (hj₂ : a + j₂ < S)
    (h : bpOf S a u j₁ = bpOf S a u j₂) : j₁ = j₂ := by
  have h1 : (a + j₁) * u ≡ (a + j₂) * u [MOD S] := by
    have e : bpOf S a u j₁ ≡ (a + j₁) * u [MOD S] := Nat.mod_modEq _ _
    have e2 : bpOf S a u j₂ ≡ (a + j₂) * u [MOD S] := Nat.mod_modEq _ _
    rw [h] at e
    exact e.symm.trans e2
  have h2 := hinj (a + j₁) (a + j₂) h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at h2
  omega

/-- Row0 segment: offsets `omegaOf` over a pos interval starting after `t0`. -/
def seg0Vals (S a t0 len : ℕ) : List ℕ :=
  (List.range len).map (fun s => omegaOf S a (t0 + 1 + s))

/-- Pair segment for index `j` (offsets `j`, `b+j` in row 1). -/
def segP (S b j : ℕ) : List ℕ :=
  [S + j, S + (b + j)]

/-- A segment for index `j`: singleton if `j < 2d-a`, else triple. -/
def segA (S a b d j : ℕ) : List ℕ :=
  if j < 2 * d - a then [S + (a + j)]
  else [S + (a + j), S + (2 * a + j), S + (a + j - d)]

/-- Block `k` in sorted-breakpoint order: `seg0(k)` then Pair/p/A of the next index. -/
def blockVals (a b u : ℕ) (Dk : ℕ → ℕ) (jk : ℕ → ℕ) (gapk : ℕ → ℕ) (d k : ℕ) : List ℕ :=
  seg0Vals (a + b) a (Dk k) (gapk k) ++ segP (a + b) b (jk ((k + 1) % d)) ++
    [2 * (a + b) + jk ((k + 1) % d)] ++ segA (a + b) a b d (jk ((k + 1) % d))

/-! ## The sorted breakpoint order -/

/-- Finset of breakpoints. -/
def bpFinset (a b u : ℕ) : Finset ℕ :=
  (Finset.range (b - a)).image (fun j => bpOf (a + b) a u j)

/-- Sorted order embedding of breakpoints (requires injectivity hypotheses). -/
noncomputable def bpEmb (a b u : ℕ) (hS : 0 < a + b) (hua : u * a ≡ 1 [MOD a + b])
    (hinj : ∀ x y : ℕ, x * u ≡ y * u [MOD a + b] → x ≡ y [MOD a + b])
    (hbS : ∀ j, j < b - a → a + j < a + b) : Fin (b - a) ↪o ℕ :=
  (bpFinset a b u).orderEmbOfFin (by
    have hinj' : ∀ x y : ℕ, x < b - a → y < b - a →
        bpOf (a + b) a u x = bpOf (a + b) a u y → x = y := by
      intro x y hx hy hxy
      exact bpOf_inj hS hua hinj (hbS x hx) (hbS y hy) hxy
    rw [bpFinset, Finset.card_image_of_injOn]
    · simp
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      exact hinj' x y hx hy hxy)

/-- `bpEmb` at `k` is in the breakpoint finset. -/
theorem bpEmb_mem {a b u : ℕ} {hS : 0 < a + b} {hua : u * a ≡ 1 [MOD a + b]}
    {hinj : ∀ x y : ℕ, x * u ≡ y * u [MOD a + b] → x ≡ y [MOD a + b]}
    {hbS : ∀ j, j < b - a → a + j < a + b} (k : Fin (b - a)) :
    bpEmb a b u hS hua hinj hbS k ∈ bpFinset a b u :=
  Finset.orderEmbOfFin_mem _ _ k

/-! ## Generic telescoping sum and segment chains -/

theorem sum_range_gap {S : ℕ} {D : ℕ → ℕ} {d : ℕ} (hdpos : 0 < d)
    (hmono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ < d → D k₁ ≤ D k₂)
    (hlt : ∀ k, k < d → D k < S) :
    ((List.range d).map (fun k => if k = 0 then (D 0 + S) - D (d - 1) else D k - D (k - 1))).sum = S := by
  have htel : ∀ m : ℕ, m ≤ d →
      ((List.range m).map (fun k => if k = 0 then (D 0 + S) - D (d - 1) else D k - D (k - 1))).sum =
        if m = 0 then 0
        else if m < d then ((D 0 + S) - D (d - 1)) + (D (m - 1) - D 0)
        else S := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ d := by omega
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [List.range_zero, List.map_nil, List.sum_nil, zero_add, if_true]
        by_cases hd1 : d = 1
        · subst hd1
          simp
        · have hne : ¬ (0 + 1 : ℕ) = 0 := by omega
          have hlt : (0 + 1 : ℕ) < d ∨ (0 + 1 : ℕ) = d := by omega
          rw [if_neg hne]
          rcases hlt with hlt | heq
          · rw [if_pos hlt]
            have h1 : (0 + 1 : ℕ) - 1 = 0 := by omega
            rw [h1]
            simp
          · rw [if_neg (by omega : ¬ (0 + 1 : ℕ) < d)]
            have hle0 : D 0 ≤ D (d - 1) := hmono 0 (d - 1) (by omega) (by omega)
            have hlt0 : D 0 < S + D 0 := by omega
            omega
      · have ih' := ih hm'
        rw [ih']
        have hstep : (if m = 0 then (D 0 + S) - D (d - 1) else D m - D (m - 1)) = D m - D (m - 1) := by
          simp [hm0]
        rw [hstep]
        by_cases hm_d : m + 1 = d
        · have hmd : m < d := by omega
          have hne : ¬ m = 0 := hm0
          have hltm : m < d := hmd
          rw [if_neg hne, if_pos hltm]
          have hne2 : ¬ m + 1 = 0 := by omega
          rw [if_neg hne2, if_neg (by omega : ¬ m + 1 < d)]
          have hle : D (m - 1) ≤ D m := hmono (m - 1) m (by omega) hmd
          have h1 : D 0 ≤ D (m - 1) := hmono 0 (m - 1) (by omega) (by omega)
          have hdm1 : D m = D (d - 1) := by
            have : m = d - 1 := by omega
            rw [this]
          have hle0 : D 0 ≤ D (d - 1) := hmono 0 (d - 1) (by omega) (by omega)
          have hltS : D (d - 1) < S := hlt (d - 1) (by omega)
          omega
        · have hmd : m < d := by omega
          have hne : ¬ m = 0 := hm0
          have hltm : m < d := hmd
          rw [if_neg hne, if_pos hltm]
          have hne2 : ¬ m + 1 = 0 := by omega
          rw [if_neg hne2, if_pos (by omega : m + 1 < d)]
          have hle : D (m - 1) ≤ D m := hmono (m - 1) m (by omega) hmd
          have h1 : m + 1 - 1 = m := by omega
          rw [h1]
          have h2 : D 0 ≤ D m := hmono 0 m (by omega) (by omega)
          have hle1 : D m ≤ D (d - 1) := hmono m (d - 1) (by omega) (by omega)
          have hltS : D (d - 1) < S := hlt (d - 1) (by omega)
          have hle0 : D 0 ≤ D (d - 1) := hmono 0 (d - 1) (by omega) (by omega)
          have hle2 : D (m - 1) ≤ D (d - 1) := hmono (m - 1) (d - 1) (by omega) (by omega)
          have hS0 : (D 0 + S) - D (d - 1) = S - (D (d - 1) - D 0) := by omega
          have heq : ((D 0 + S) - D (d - 1)) + (D (m - 1) - D 0) + (D m - D (m - 1)) =
              ((D 0 + S) - D (d - 1)) + (D m - D 0) := by
            have e1 : D 0 ≤ D (m - 1) := hmono 0 (m - 1) (by omega) (by omega)
            have e2 : D (m - 1) ≤ D m := hle
            have e3 : D 0 ≤ D m := h2
            have hsub : D (m - 1) - D 0 + (D m - D (m - 1)) = D m - D 0 := by
              obtain ⟨x, hx⟩ : ∃ x, D (m - 1) = D 0 + x := ⟨D (m - 1) - D 0, by omega⟩
              obtain ⟨y, hy⟩ : ∃ y, D m = D (m - 1) + y := ⟨D m - D (m - 1), by omega⟩
              rw [hx] at hy ⊢
              simp [Nat.add_sub_cancel_left]
              omega
            omega
          omega
  have h := htel d le_rfl
  rw [if_neg (by omega : ¬ d = 0), if_neg (by omega : ¬ d < d)] at h
  exact h

theorem omegaOf_succ_rel {S a b t : ℕ} (hS : 0 < S) (hS2 : S = a + b) :
    valRel2 a b (omegaOf S a t) (omegaOf S a (t + 1)) := by
  have hlt : omegaOf S a t < S := omegaOf_lt hS
  have hlt2 : omegaOf S a (t + 1) < S := omegaOf_lt hS
  have hmodeq : omegaOf S a (t + 1) ≡ omegaOf S a t + a [MOD S] := by
    calc omegaOf S a (t + 1) ≡ (t + 1) * a [MOD S] := Nat.mod_modEq _ _
      _ = t * a + a := by ring
      _ ≡ t * a % S + a [MOD S] := (Nat.ModEq.add_right a (Nat.mod_modEq _ _)).symm
  by_cases hwrap : omegaOf S a t + a < S
  · have heq : omegaOf S a (t + 1) = omegaOf S a t + a := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hwrap] at hmodeq
      exact hmodeq
    unfold valRel2
    left
    omega
  · have hge : S ≤ omegaOf S a t + a := by omega
    have hlt3 : omegaOf S a t + a < S + S := by omega
    have heq : (omegaOf S a t + a) % S = omegaOf S a (t + 1) := by
      have h1 : omegaOf S a (t + 1) % S = (omegaOf S a t + a) % S := hmodeq
      rw [Nat.mod_eq_of_lt hlt2] at h1
      exact h1.symm
    have heq2 : (omegaOf S a t + a) % S = omegaOf S a t + a - S := by
      have h1 : omegaOf S a t + a - S < S := by omega
      have h2 : omegaOf S a t + a = (omegaOf S a t + a - S) + S := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    rw [heq2] at heq
    unfold valRel2
    right; right; right
    omega

theorem seg0_chain {S a b t0 len : ℕ} (hS : 0 < S) (hS2 : S = a + b) :
    (seg0Vals S a t0 len).IsChain (valRel2 a b) := by
  unfold seg0Vals
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
  have h1 : omegaOf S a (t0 + 1 + (i + 1)) = omegaOf S a ((t0 + 1 + i) + 1) := by ring_nf
  rw [h1]
  exact omegaOf_succ_rel hS hS2

theorem seg0_headVal {S a t0 len : ℕ} (hlen : 0 < len) :
    (seg0Vals S a t0 len).head? = some (omegaOf S a (t0 + 1)) := by
  unfold seg0Vals
  rw [List.head?_map]
  have hne : ¬ len = 0 := by omega
  simp [List.head?_range, hne]

theorem seg0_lastVal {S a t0 len : ℕ} (hlen : 0 < len) :
    (seg0Vals S a t0 len).getLast? = some (omegaOf S a (t0 + len)) := by
  unfold seg0Vals
  rw [List.getLast?_map]
  have hne : ¬ len = 0 := by omega
  simp only [List.getLast?_range, hne, if_false, Option.map_some]
  congr 2
  omega

theorem segP_chain {S a b j : ℕ} (hab : a < b) :
    (segP S b j).IsChain (valRel2 a b) := by
  unfold segP
  rw [List.isChain_pair]
  unfold valRel2
  right; right; left
  ring_nf

theorem segA_chain {S a b d j : ℕ} (hda : d ≤ a) (hbd : b = a + d) :
    (segA S a b d j).IsChain (valRel2 a b) := by
  unfold segA
  by_cases hj : j < 2 * d - a
  · rw [if_pos hj]
    exact List.isChain_singleton _
  · rw [if_neg hj]
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_cons, List.length_singleton, List.length_nil] at hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_singleton]
      unfold valRel2
      left
      ring_nf
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_singleton]
      unfold valRel2
      right; right; right
      have hle : d ≤ a + j := by omega
      omega

theorem segA_headVal {S a b d j : ℕ} :
    (segA S a b d j).head? = some (S + (a + j)) := by
  unfold segA
  by_cases hj : j < 2 * d - a <;> simp [hj]

theorem segA_lastVal {S a b d j : ℕ} :
    (segA S a b d j).getLast? =
      some (if j < 2 * d - a then S + (a + j) else S + (a + j - d)) := by
  unfold segA
  by_cases hj : j < 2 * d - a <;> simp [hj]

/-- The main tour theorem. -/
theorem exists_tour_alpha2 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) (hα : b / (b - a) = 2) :
    ∃ E : Finset (Sym2 (Fin (2 * (a + b) + (b - a)))),
      IsTour (piGraph a b (2 * (a + b) + (b - a))) E := by
  -- abbreviations
  set d := b - a with hd_def
  set S := a + b with hS_def
  have hdpos : 0 < d := by omega
  have hα2 := alpha2_facts hab hb2 hd hα
  have hda : d ≤ a := hα2.1
  have ha2d : a < 2 * d := hα2.2
  have hSpos : 0 < S := by omega
  have hcopS : Nat.Coprime a S := coprime_add hcop
  obtain ⟨u, hu1, huS, hinj⟩ := exists_pos_inv hSpos hcopS
  have hua : u * a ≡ 1 [MOD S] := by
    rw [Nat.ModEq]
    exact hu1
  have hbS : ∀ j, j < d → a + j < S := by
    intro j hj
    omega
  -- sorted breakpoints
  set emb := bpEmb a b u hSpos hua hinj hbS with hemb
  have hemb_mem : ∀ k : Fin d, emb k ∈ bpFinset a b u := fun k => bpEmb_mem k
  -- Dk k for k<d, extended arbitrarily outside
  set Dk : ℕ → ℕ := fun k => if h : k < d then emb ⟨k, h⟩ else 0 with hDk
  have hDk_lt : ∀ k, k < d → Dk k < S := by
    intro k hk
    rw [hDk]
    simp only [hk, dif_pos]
    have hmem := hemb_mem ⟨k, hk⟩
    rw [bpFinset] at hmem
    obtain ⟨j, hj, hjj⟩ := Finset.mem_image.mp hmem
    rw [← hjj]
    exact bpOf_lt hSpos
  have hDk_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ < d → Dk k₁ ≤ Dk k₂ := by
    intro k₁ k₂ hk h2
    have h1 : k₁ < d := by omega
    rw [hDk]
    simp only [h1, h2, dif_pos]
    by_cases heq : k₁ = k₂
    · subst heq; exact le_rfl
    · have hlt : (⟨k₁, h1⟩ : Fin d) < ⟨k₂, h2⟩ := by
        rw [Fin.lt_def]; simp; omega
      exact le_of_lt (emb.strictMono hlt)
  -- jk : original index with bp(jk k) = Dk k
  have hex : ∀ k, k < d → ∃ j, j < d ∧ bpOf S a u j = Dk k := by
    intro k hk
    have hmem := hemb_mem ⟨k, hk⟩
    rw [bpFinset] at hmem
    obtain ⟨j, hj, hjj⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at hj
    refine ⟨j, hj, ?_⟩
    rw [hDk]
    simp only [hk, dif_pos]
    exact hjj
  -- non-dependent choice: extend jk by 0 outside [0,d)
  set jk : ℕ → ℕ := fun k => if h : k < d then Classical.choose (hex k h) else 0 with hjk_def
  have hjk_spec : ∀ k (h : k < d), jk k < d ∧ bpOf S a u (jk k) = Dk k := by
    intro k hk
    rw [hjk_def]
    simp only [hk, dif_pos]
    exact Classical.choose_spec (hex k hk)
  have hjk_lt' : ∀ k, k < d → jk k < d := fun k hk => (hjk_spec k hk).1
  have hjk_eq' : ∀ k, k < d → bpOf S a u (jk k) = Dk k := fun k hk => (hjk_spec k hk).2
  have hjk_inj : ∀ k₁ k₂, k₁ < d → k₂ < d → jk k₁ = jk k₂ → k₁ = k₂ := by
    intro k₁ k₂ h1 h2 heq
    have e1 : Dk k₁ = Dk k₂ := by rw [← hjk_eq' k₁ h1, ← hjk_eq' k₂ h2, heq]
    rw [hDk] at e1
    simp only [h1, h2, dif_pos] at e1
    have hinjE := emb.injective e1
    exact congrArg Fin.val hinjE
  have hjk_surj : ∀ j, j < d → ∃ k, k < d ∧ jk k = j := by
    intro j hj
    have hmem : bpOf S a u j ∈ bpFinset a b u := by
      rw [bpFinset]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    have hrange : Set.range (emb) = bpFinset a b u := Finset.range_orderEmbOfFin _ _
    obtain ⟨k, hk⟩ : ∃ k : Fin d, emb k = bpOf S a u j := by
      have : bpOf S a u j ∈ Set.range emb := by
        rw [hrange]; exact hmem
      obtain ⟨k', hk'⟩ := this
      exact ⟨k', hk'⟩
    refine ⟨k.val, k.isLt, ?_⟩
    have heq1 : bpOf S a u (jk k.val) = Dk k.val := hjk_eq' k.val k.isLt
    have heq2 : Dk k.val = bpOf S a u j := by
      rw [hDk]
      simp only [k.isLt, dif_pos]
      exact hk
    rw [heq2] at heq1
    exact bpOf_inj hSpos hua hinj (hbS _ (hjk_lt' k.val k.isLt)) (hbS j hj) heq1
  -- gaps in sorted order: gapk k = length of seg0(k)
  set gapk : ℕ → ℕ := fun k =>
    if k + 1 < d then Dk (k + 1) - Dk k else (Dk 0 + S) - Dk (d - 1) with hgapk
  have hgapk_pos : ∀ k, k < d → 0 < gapk k := by
    intro k hk
    rw [hgapk]
    by_cases h1 : k + 1 < d
    · simp only [h1, if_true]
      have hlt : Dk k < Dk (k + 1) := by
        have hmono : emb ⟨k, hk⟩ < emb ⟨k + 1, h1⟩ :=
          emb.strictMono (show (⟨k, hk⟩ : Fin d) < ⟨k + 1, h1⟩ by
            rw [Fin.lt_def]; simp)
        have e1 : Dk k = emb ⟨k, hk⟩ := by
          rw [hDk]; simp only [hk, dif_pos]
        have e2 : Dk (k + 1) = emb ⟨k + 1, h1⟩ := by
          rw [hDk]; simp only [h1, dif_pos]
        rw [e1, e2]
        exact hmono
      omega
    · simp only [h1, if_false]
      have hk1 : k = d - 1 := by omega
      subst hk1
      have hlt : Dk 0 < S := hDk_lt 0 hdpos
      have hle : Dk 0 ≤ Dk (d - 1) := hDk_mono 0 (d - 1) (by omega) (by omega)
      have hlt2 : Dk (d - 1) < S := hDk_lt (d - 1) (by omega)
      omega
  have hseg0_last : ∀ k, k < d → gapk k > 0 ∧
      (seg0Vals S a (Dk k) (gapk k)).getLast? =
        some (omegaOf S a (Dk ((k + 1) % d))) := by
    intro k hk
    refine ⟨hgapk_pos k hk, ?_⟩
    rw [seg0_lastVal (hgapk_pos k hk)]
    have e1 : Dk k + gapk k ≡ Dk ((k + 1) % d) [MOD S] := by
      rw [hgapk]
      by_cases h1 : k + 1 < d
      · simp only [h1, if_true]
        have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt h1
        rw [hmod]
        have hle : Dk k ≤ Dk (k + 1) := hDk_mono k (k + 1) (by omega) h1
        have e : Dk k + (Dk (k + 1) - Dk k) = Dk (k + 1) := by omega
        rw [e]
      · simp only [h1, if_false]
        have hk1 : k = d - 1 := by omega
        subst hk1
        have hmod : (d - 1 + 1) % d = 0 := by
          have : d - 1 + 1 = d := by omega
          rw [this, Nat.mod_self]
        rw [hmod]
        have hle : Dk 0 ≤ Dk (d - 1) := hDk_mono 0 (d - 1) (by omega) (by omega)
        have hlt : Dk (d - 1) < S := hDk_lt (d - 1) (by omega)
        have e : Dk (d - 1) + ((Dk 0 + S) - Dk (d - 1)) = Dk 0 + S := by omega
        rw [e]
        have hlt0 : Dk 0 < S := hDk_lt 0 hdpos
        unfold Nat.ModEq
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt0]
    have e2 : omegaOf S a (Dk k + gapk k) = omegaOf S a (Dk ((k + 1) % d)) := by
      have hmul : (Dk k + gapk k) * a ≡ Dk ((k + 1) % d) * a [MOD S] :=
        Nat.ModEq.mul_right a e1
      rw [Nat.ModEq] at hmul
      exact hmul
    rw [e2]
  have hseg0_head : ∀ k, k < d →
      (seg0Vals S a (Dk k) (gapk k)).head? = some (omegaOf S a (Dk k + 1)) := by
    intro k hk
    exact seg0_headVal (hgapk_pos k hk)
  -- omega at breakpoints = a + jk
  have homega_bp : ∀ k, k < d → omegaOf S a (Dk k) = a + jk k := by
    intro k hk
    have e1 : Dk k = posOf S u (a + jk k) := by
      rw [← hjk_eq' k hk]
      rfl
    rw [e1]
    exact omegaOf_posOf_eq hSpos hua (hbS _ (hjk_lt' k hk))
  -- tourVals
  set tourVals : List ℕ := (List.range d).flatMap
    (fun k => blockVals a b u Dk jk gapk d k) with htour
  have hS_eq : S = a + b := rfl
  have hb_eq : b = a + d := by omega
  -- block chain
  have hblock_chain : ∀ k, k < d →
      (blockVals a b u Dk jk gapk d k).IsChain (valRel2 a b) := by
    intro k hk
    have hk1 : (k + 1) % d < d := Nat.mod_lt _ hdpos
    set jp := jk ((k + 1) % d) with hjp
    have hjp_lt : jp < d := hjk_lt' _ hk1
    have hseg0c : (seg0Vals S a (Dk k) (gapk k)).IsChain (valRel2 a b) :=
      seg0_chain hSpos hS_eq
    have hpairc : (segP S b jp).IsChain (valRel2 a b) := segP_chain hab
    have hAc : (segA S a b d jp).IsChain (valRel2 a b) := segA_chain hda hb_eq
    have hgap_pos := hgapk_pos k hk
    have hJ1 : ∀ x ∈ (seg0Vals S a (Dk k) (gapk k)).getLast?, ∀ y ∈ (segP S b jp).head?,
        valRel2 a b x y := by
      intro x hx y hy
      rw [(hseg0_last k hk).2] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      have hhead : (segP S b jp).head? = some (S + jp) := by
        unfold segP; simp
      rw [hhead] at hy
      simp only [Option.mem_some_iff] at hy
      subst hy
      have e1 : omegaOf S a (Dk ((k + 1) % d)) = a + jp := homega_bp _ hk1
      rw [e1]
      unfold valRel2
      right; right; left
      have eS : S = a + b := rfl
      omega
    have hJ2 : ∀ x ∈ (segP S b jp).getLast?, ∀ y ∈ ([2 * S + jp] : List ℕ).head?,
        valRel2 a b x y := by
      intro x hx y hy
      have hgl : (segP S b jp).getLast? = some (S + (b + jp)) := by
        unfold segP; simp
      rw [hgl] at hx
      simp only [Option.mem_some_iff] at hx
      subst hx
      simp only [List.head?_singleton, Option.mem_some_iff] at hy
      subst hy
      unfold valRel2
      left
      have eS : S = a + b := rfl
      omega
    have hJ3 : ∀ x ∈ ([2 * S + jp] : List ℕ).getLast?, ∀ y ∈ (segA S a b d jp).head?,
        valRel2 a b x y := by
      intro x hx y hy
      simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
      subst hx
      rw [segA_headVal] at hy
      simp only [Option.mem_some_iff] at hy
      subst hy
      unfold valRel2
      right; right; right
      have eS : S = a + b := rfl
      rw [eS]
      ring
    have step1 : ((seg0Vals S a (Dk k) (gapk k)) ++ (segP S b jp)).IsChain (valRel2 a b) :=
      chain_append2 hseg0c hpairc hJ1
    have step2 : (((seg0Vals S a (Dk k) (gapk k)) ++ (segP S b jp)) ++ [2 * S + jp]).IsChain (valRel2 a b) := by
      refine chain_append2 step1 (List.isChain_singleton _) ?_
      intro x hx y hy
      have hgl : ((seg0Vals S a (Dk k) (gapk k)) ++ (segP S b jp)).getLast? = (segP S b jp).getLast? := by
        have hne : segP S b jp ≠ [] := by unfold segP; simp
        rw [List.getLast?_append_of_ne_nil]
        exact hne
      rw [hgl] at hx
      exact hJ2 x hx y hy
    have step3 : ((((seg0Vals S a (Dk k) (gapk k)) ++ (segP S b jp)) ++ [2 * S + jp]) ++
        (segA S a b d jp)).IsChain (valRel2 a b) := by
      refine chain_append2 step2 hAc ?_
      intro x hx y hy
      have hgl : (((seg0Vals S a (Dk k) (gapk k)) ++ (segP S b jp)) ++ [2 * S + jp]).getLast? =
          some (2 * S + jp) := by
        rw [List.getLast?_append_of_ne_nil]
        · simp
        · simp
      rw [hgl] at hx
      exact hJ3 x hx y hy
    unfold blockVals
    exact step3
  -- block head/last values
  have hblock_head : ∀ k, k < d →
      (blockVals a b u Dk jk gapk d k).head? = some (omegaOf S a (Dk k + 1)) := by
    intro k hk
    unfold blockVals
    have hne : seg0Vals (a + b) a (Dk k) (gapk k) ≠ [] := by
      intro hempty
      have hmem : omegaOf (a + b) a (Dk k + 1) ∈ seg0Vals (a + b) a (Dk k) (gapk k) := by
        unfold seg0Vals
        rw [List.mem_map]
        exact ⟨0, List.mem_range.mpr (hgapk_pos k hk), by simp⟩
      rw [hempty] at hmem
      simp at hmem
    have hne2 : (seg0Vals (a + b) a (Dk k) (gapk k) ++ segP (a + b) b (jk ((k + 1) % d))) ≠ [] := by
      intro hempty
      rw [List.append_eq_nil_iff] at hempty
      exact hne hempty.1
    have hne3 : (seg0Vals (a + b) a (Dk k) (gapk k) ++ segP (a + b) b (jk ((k + 1) % d)) ++
        [2 * (a + b) + jk ((k + 1) % d)]) ≠ [] := by
      intro hempty
      rw [List.append_eq_nil_iff] at hempty
      exact hne2 hempty.1
    rw [List.head?_append_of_ne_nil _ hne3, List.head?_append_of_ne_nil _ hne2,
      List.head?_append_of_ne_nil _ hne]
    exact hseg0_head k hk
  have hA_last_val : ∀ j, j < d →
      (segA S a b d j).getLast? =
        some (if j < 2 * d - a then S + (a + j) else S + (a + j - d)) :=
    fun j _ => segA_lastVal
  have hblock_last : ∀ k, k < d →
      (blockVals a b u Dk jk gapk d k).getLast? =
        some (if jk ((k + 1) % d) < 2 * d - a then S + (a + jk ((k + 1) % d))
          else S + (a + jk ((k + 1) % d) - d)) := by
    intro k hk
    unfold blockVals
    have hne : segA (a + b) a b d (jk ((k + 1) % d)) ≠ [] := by
      intro hempty
      have hmem : (a + b) + (a + jk ((k + 1) % d)) ∈ segA (a + b) a b d (jk ((k + 1) % d)) := by
        unfold segA
        by_cases hj : jk ((k + 1) % d) < 2 * d - a <;> simp [hj]
      rw [hempty] at hmem
      simp at hmem
    rw [List.getLast?_append_of_ne_nil _ hne]
    exact segA_lastVal
  -- junction between consecutive blocks (J5)
  have hblock_junction : ∀ k, k + 1 < d →
      ∀ x ∈ (blockVals a b u Dk jk gapk d k).getLast?,
      ∀ y ∈ (blockVals a b u Dk jk gapk d (k + 1)).head?, valRel2 a b x y := by
    intro k hk x hx y hy
    rw [hblock_last k (by omega)] at hx
    simp only [Option.mem_some_iff] at hx
    subst hx
    rw [hblock_head (k + 1) hk] at hy
    simp only [Option.mem_some_iff] at hy
    subst hy
    have hk1 : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt hk
    have e1 : Dk (k + 1) = bpOf S a u (jk (k + 1)) := (hjk_eq' (k + 1) hk).symm
    have e2 : omegaOf S a (Dk (k + 1) + 1) = 2 * a + jk (k + 1) := by
      have hlt : 2 * a + jk (k + 1) < S := by
        have := hjk_lt' (k + 1) hk
        omega
      have hmod : (Dk (k + 1) + 1) * a ≡ 2 * a + jk (k + 1) [MOD S] := by
        have hm1 : (Dk (k + 1) + 1) * a = Dk (k + 1) * a + a := by ring
        have hbp : Dk (k + 1) * a ≡ a + jk (k + 1) [MOD S] := by
          have h1 : omegaOf S a (Dk (k + 1)) = a + jk (k + 1) := homega_bp (k + 1) hk
          unfold omegaOf at h1
          have hlt1 : a + jk (k + 1) < S := hbS _ (hjk_lt' (k + 1) hk)
          rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1]
          exact h1
        calc (Dk (k + 1) + 1) * a = Dk (k + 1) * a + a := hm1
          _ ≡ (a + jk (k + 1)) + a [MOD S] := Nat.ModEq.add_right a hbp
          _ = 2 * a + jk (k + 1) := by ring
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    rw [e2, hk1]
    by_cases hj : jk (k + 1) < 2 * d - a
    · rw [if_pos hj]
      unfold valRel2
      right; right; right
      have eS : S = a + b := rfl
      omega
    · rw [if_neg hj]
      unfold valRel2
      right; left
      have eS : S = a + b := rfl
      have hbd : b = a + d := hb_eq
      have hle : d ≤ a + jk (k + 1) := by
        have := hjk_lt' (k + 1) hk
        omega
      omega
  -- whole-list chain by induction on blocks
  have hflat_chain : ∀ m, m ≤ d →
      ((List.range m).flatMap (fun k => blockVals a b u Dk jk gapk d k)).IsChain (valRel2 a b) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ d := by omega
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      have hseg : (blockVals a b u Dk jk gapk d m).IsChain (valRel2 a b) :=
        hblock_chain m (by omega)
      by_cases hm0 : m = 0
      · subst hm0
        simp only [List.range_zero, List.flatMap_nil, List.nil_append]
        exact hseg
      · refine chain_append2 (ih hm') hseg ?_
        intro x hx y hy
        have hmem0 : ∀ k' : ℕ, k' < d → omegaOf S a (Dk k' + 1) ∈
            blockVals a b u Dk jk gapk d k' := by
          intro k' hk'
          unfold blockVals seg0Vals
          apply List.mem_append_left
          apply List.mem_append_left
          apply List.mem_append_left
          rw [List.mem_map]
          exact ⟨0, List.mem_range.mpr (hgapk_pos k' hk'), by simp [hS_def]⟩
        have hgl : ((List.range m).flatMap (fun k => blockVals a b u Dk jk gapk d k)).getLast? =
            (blockVals a b u Dk jk gapk d (m - 1)).getLast? := by
          have h1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [h1, List.range_succ, List.flatMap_append]
          simp only [List.flatMap_singleton]
          rw [List.getLast?_append_of_ne_nil]
          intro hempty
          have hmem := hmem0 (m - 1) (by omega)
          rw [hempty] at hmem
          simp at hmem
        rw [hgl] at hx
        have hjun := hblock_junction (m - 1) (by omega)
        have e1 : m - 1 + 1 = m := by omega
        rw [e1] at hjun
        exact hjun x hx y hy
  have htour_chain : tourVals.IsChain (valRel2 a b) := hflat_chain d le_rfl
  -- length: sum of gaps
  have hsum_gapk : ((List.range d).map gapk).sum = S := by
    have htel : ∀ m : ℕ, m ≤ d - 1 →
        ((List.range m).map (fun k => Dk (k + 1) - Dk k)).sum = Dk m - Dk 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' : m ≤ d - 1 := by omega
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [ih hm']
        have hle : Dk 0 ≤ Dk m := hDk_mono 0 m (by omega) (by omega)
        have hle2 : Dk m ≤ Dk (m + 1) := hDk_mono m (m + 1) (by omega) (by omega)
        have h1 : Dk m - Dk 0 + (Dk (m + 1) - Dk m) = Dk (m + 1) - Dk 0 := by omega
        exact h1
    have hsplit : (List.range d).map gapk =
        ((List.range (d - 1)).map (fun k => Dk (k + 1) - Dk k)) ++
        [((Dk 0 + S) - Dk (d - 1))] := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, List.range_succ, List.map_append, List.map_singleton]
      congr 1
      · apply List.map_congr_left
        intro k hk
        simp only [List.mem_range] at hk
        rw [hgapk]
        simp only [show k + 1 < d by omega, if_true]
      · rw [hgapk]
        have hnd : ¬ (d - 1 + 1 < d) := by omega
        simp only [hnd, if_false]
    rw [hsplit, List.sum_append, htel (d - 1) le_rfl]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hle : Dk 0 ≤ Dk (d - 1) := hDk_mono 0 (d - 1) (by omega) (by omega)
    have hle2 : Dk (d - 1) ≤ Dk 0 + S := by
      have := hDk_lt (d - 1) (by omega)
      omega
    omega
  have hgapk_le : ∀ k, k < d → gapk k ≤ S := by
    intro k hk
    rw [hgapk]
    by_cases h1 : k + 1 < d
    · simp only [h1, if_true]
      have hle1 : Dk k ≤ Dk (k + 1) := hDk_mono k (k + 1) (by omega) h1
      have hle2 : Dk (k + 1) ≤ Dk (d - 1) := hDk_mono (k + 1) (d - 1) (by omega) (by omega)
      have hle0 : Dk 0 ≤ Dk k := hDk_mono 0 k (by omega) hk
      have hlt : Dk (d - 1) < S := hDk_lt (d - 1) (by omega)
      omega
    · simp only [h1, if_false]
      have hle : Dk 0 ≤ Dk (d - 1) := hDk_mono 0 (d - 1) (by omega) (by omega)
      omega
  have homega_inj_interval : ∀ {t₁ t₂ lo len : ℕ}, len ≤ S →
      lo < t₁ → t₁ ≤ lo + len → lo < t₂ → t₂ ≤ lo + len →
      omegaOf S a t₁ = omegaOf S a t₂ → t₁ = t₂ := by
    intro t₁ t₂ lo len hlen h1 h2 h3 h4 heq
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
          have hm1 : t₁ % S < S := Nat.mod_lt _ hSpos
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
          have hm1 : t₂ % S < S := Nat.mod_lt _ hSpos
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
  -- bound
  have htour_bound : ∀ v ∈ tourVals, v < 2 * S + d := by
    intro v hv
    rw [htour] at hv
    simp only [List.mem_flatMap, List.mem_range] at hv
    obtain ⟨k, hk, hvk⟩ := hv
    have hk1 : (k + 1) % d < d := Nat.mod_lt _ hdpos
    have hjp : jk ((k + 1) % d) < d := hjk_lt' _ hk1
    have hSeq : S = a + b := rfl
    rw [blockVals] at hvk
    by_cases hjA : jk ((k + 1) % d) < 2 * d - a
    · simp only [segA, hjA, if_true, List.mem_append, List.mem_singleton] at hvk
      rcases hvk with ((hvk | hvk) | hvk) | hvk
      · obtain ⟨s2, _hs2, rfl⟩ : ∃ s ∈ List.range (gapk k), omegaOf (a + b) a (Dk k + 1 + s) = v := by
          have hv2 : v ∈ (List.range (gapk k)).map (fun s => omegaOf (a + b) a (Dk k + 1 + s)) := hvk
          exact List.mem_map.mp hv2
        have hz : omegaOf (a + b) a (Dk k + 1 + s2) < S := omegaOf_lt hSpos
        omega
      · unfold segP at hvk
        simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hvk
        rcases hvk with rfl | rfl <;> omega
      · omega
      · omega
    · simp only [segA, hjA, if_false, List.mem_append, List.mem_singleton] at hvk
      rcases hvk with ((hvk | hvk) | hvk) | hvk
      · obtain ⟨s2, _hs2, rfl⟩ : ∃ s ∈ List.range (gapk k), omegaOf (a + b) a (Dk k + 1 + s) = v := by
          have hv2 : v ∈ (List.range (gapk k)).map (fun s => omegaOf (a + b) a (Dk k + 1 + s)) := hvk
          exact List.mem_map.mp hv2
        have hz : omegaOf (a + b) a (Dk k + 1 + s2) < S := omegaOf_lt hSpos
        omega
      · unfold segP at hvk
        simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hvk
        rcases hvk with rfl | rfl <;> omega
      · omega
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hvk
        rcases hvk with rfl | rfl | rfl <;> omega
  have hp_of_pos : ∀ t, t < S → posOf S u (omegaOf S a t) = t := by
    intro t ht
    exact posOf_omegaOf_eq hSpos hua ht
  have hp_of_mod : ∀ t, posOf S u (omegaOf S a t) = t % S := by
    intro t
    have h := posOf_omegaOf_modeq (S := S) (a := a) (u := u) (t := t) hua
    have hlt1 : posOf S u (omegaOf S a t) < S := posOf_lt hSpos
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1] at h
    exact h
  have hseg0_mem_char : ∀ k, k < d → ∀ v ∈ seg0Vals S a (Dk k) (gapk k),
      ∃ t, Dk k < t ∧ t ≤ Dk k + gapk k ∧ omegaOf S a t = v ∧ posOf S u v = t % S := by
    intro k hk v hv
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ List.range (gapk k), omegaOf S a (Dk k + 1 + s) = v := by
      have hv2 : v ∈ (List.range (gapk k)).map (fun s => omegaOf S a (Dk k + 1 + s)) := hv
      exact List.mem_map.mp hv2
    rw [List.mem_range] at hs
    exact ⟨Dk k + 1 + s, by omega, by omega, rfl, hp_of_mod _⟩
  have hgap_le_chain : ∀ k₁ k₂, k₁ < k₂ → k₂ < d → Dk k₁ + gapk k₁ ≤ Dk k₂ := by
    intro k₁ k₂ hk12 hk2
    have hk11 : k₁ + 1 < d := by omega
    rw [hgapk]
    simp only [hk11, if_true]
    have hle := hDk_mono (k₁ + 1) k₂ (by omega) hk2
    have hle2 : Dk k₁ ≤ Dk (k₁ + 1) := hDk_mono k₁ (k₁ + 1) (by omega) hk11
    omega
  have htop : ∀ k, k < d → Dk k + gapk k ≤ Dk 0 + S := by
    intro k hk
    have hle0 : ∀ j, j < d → Dk 0 ≤ Dk j := fun j hj => hDk_mono 0 j (by omega) hj
    have hle : Dk 0 ≤ Dk (d - 1) := hle0 (d - 1) (by omega)
    have hlt : Dk (d - 1) < S := hDk_lt (d - 1) (by omega)
    rw [hgapk]
    by_cases h1 : k + 1 < d
    · simp only [h1, if_true]
      have h1le : Dk k ≤ Dk (k + 1) := hDk_mono k (k + 1) (by omega) h1
      have h2le : Dk (k + 1) ≤ Dk (d - 1) := hDk_mono (k + 1) (d - 1) (by omega) (by omega)
      omega
    · simp only [h1, if_false]
      have hk1 : k = d - 1 := by omega
      have hk1' : Dk k = Dk (d - 1) := by rw [hk1]
      rw [hk1']
      omega
  have hseg0_disj : ∀ k₁ k₂, k₁ < d → k₂ < d → k₁ < k₂ →
      ∀ v, v ∈ seg0Vals S a (Dk k₁) (gapk k₁) → v ∉ seg0Vals S a (Dk k₂) (gapk k₂) := by
    intro k₁ k₂ hk1 hk2 hk12 v hv1 hv2
    obtain ⟨t₁, ht1a, ht1b, _hov1, hp1⟩ := hseg0_mem_char k₁ hk1 v hv1
    obtain ⟨t₂, ht2a, ht2b, _hov2, hp2⟩ := hseg0_mem_char k₂ hk2 v hv2
    have hpos : t₁ % S = t₂ % S := by rw [← hp1, ← hp2]
    have hple := hgap_le_chain k₁ k₂ hk12 hk2
    have htop2 := htop k₂ hk2
    have hD2 := hDk_lt k₂ hk2
    have hD01 : Dk 0 ≤ Dk k₁ := hDk_mono 0 k₁ (by omega) hk1
    by_cases hc1 : t₁ < S
    · by_cases hc2 : t₂ < S
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hpos
        omega
      · obtain ⟨x₂, hx2⟩ : ∃ x₂, t₂ = S + x₂ := ⟨t₂ - S, by omega⟩
        have hx2S : x₂ < S := by omega
        have e2 : t₂ % S = x₂ := by
          have e3 : S + x₂ = x₂ + S := by ring
          rw [hx2, e3, Nat.add_mod_right, Nat.mod_eq_of_lt hx2S]
        rw [Nat.mod_eq_of_lt hc1, e2] at hpos
        omega
    · omega
  have hseg0_nodup : ∀ k, k < d → (seg0Vals S a (Dk k) (gapk k)).Nodup := by
    intro k hk
    apply List.Nodup.map_on _ (List.nodup_range)
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    have hle := hgapk_le k hk
    have h := homega_inj_interval (t₁ := Dk k + 1 + x) (t₂ := Dk k + 1 + y)
      (lo := Dk k) (len := gapk k) hle (by omega) (by omega) (by omega) (by omega) hxy
    omega
  have hsegP_nodup : ∀ j, j < d → (segP S b j).Nodup := by
    intro j hj
    unfold segP
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton]
    omega
  have hsegA_nodup : ∀ j, j < d → (segA S a b d j).Nodup := by
    intro j hj
    unfold segA
    by_cases hj2 : j < 2 * d - a
    · rw [if_pos hj2]
      exact List.nodup_singleton _
    · rw [if_neg hj2]
      have h3 : (S + (a + j) : ℕ) ≠ S + (2 * a + j) ∧ (S + (a + j) : ℕ) ≠ S + (a + j - d) ∧
          (S + (2 * a + j) : ℕ) ≠ S + (a + j - d) := by
        refine ⟨by omega, by omega, by omega⟩
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false]
        exact fun h => Or.elim h h3.1 h3.2.1
      · simp only [List.mem_singleton]
        exact h3.2.2
  have hblock_nodup : ∀ k, k < d → (blockVals a b u Dk jk gapk d k).Nodup := by
    intro k hk
    have hk1 : (k + 1) % d < d := Nat.mod_lt _ hdpos
    have hjp : jk ((k + 1) % d) < d := hjk_lt' _ hk1
    have hSeq : S = a + b := rfl
    have hbd2 : b = a + d := hb_eq
    unfold blockVals
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hseg0_nodup k hk, hsegP_nodup _ hjp, ?_⟩
        intro x hx y hy hxy
        have hxlt : x < S := by
          obtain ⟨s, _hs, rfl⟩ : ∃ s ∈ List.range (gapk k), omegaOf (a + b) a (Dk k + 1 + s) = x := by
            have hx2 : x ∈ (List.range (gapk k)).map (fun s => omegaOf (a + b) a (Dk k + 1 + s)) := hx
            exact List.mem_map.mp hx2
          exact omegaOf_lt hSpos
        unfold segP at hy
        simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hy
        have hyge : S ≤ y := by
          rcases hy with rfl | rfl <;> omega
        omega
      · exact List.nodup_singleton _
      · intro x hx y hy hxy
        have hxlt : x < S := by
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · obtain ⟨s, _hs, rfl⟩ : ∃ s ∈ List.range (gapk k), omegaOf (a + b) a (Dk k + 1 + s) = x := by
              have hx2 : x ∈ (List.range (gapk k)).map (fun s => omegaOf (a + b) a (Dk k + 1 + s)) := hx
              exact List.mem_map.mp hx2
            exact omegaOf_lt hSpos
          · unfold segP at hx
            simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
            have hxge : S ≤ x := by
              rcases hx with rfl | rfl <;> omega
            have hy2 : y = 2 * (a + b) + jk ((k + 1) % d) := by
              have hy3 : y ∈ ([2 * (a + b) + jk ((k + 1) % d)] : List ℕ) := hy
              simpa using hy3
            omega
        simp only [List.mem_singleton] at hy
        have hyge : 2 * (a + b) ≤ y := by omega
        omega
    · exact hsegA_nodup _ hjp
    · intro x hx y hy hxy
      rw [List.mem_append] at hx
      have hxS : x < S := by
        rcases hx with hx | hx
        · rw [List.mem_append] at hx
          rcases hx with hx | hx
          · obtain ⟨s, _hs, rfl⟩ : ∃ s ∈ List.range (gapk k), omegaOf (a + b) a (Dk k + 1 + s) = x := by
              have hx2 : x ∈ (List.range (gapk k)).map (fun s => omegaOf (a + b) a (Dk k + 1 + s)) := hx
              exact List.mem_map.mp hx2
            exact omegaOf_lt hSpos
          · unfold segP at hx
            simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
            have hxge : S ≤ x := by
              rcases hx with rfl | rfl <;> omega
            have hyb : y = (a + b) + (a + jk ((k + 1) % d)) ∨
                y = (a + b) + (2 * a + jk ((k + 1) % d)) ∨
                y = (a + b) + (a + jk ((k + 1) % d) - d) := by
              by_cases hj2'' : jk ((k + 1) % d) < 2 * d - a
              · unfold segA at hy
                rw [if_pos hj2''] at hy
                simp only [List.mem_singleton] at hy
                exact Or.inl hy
              · unfold segA at hy
                rw [if_neg hj2''] at hy
                simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hy
                exact hy
            have hxb : x = (a + b) + jk ((k + 1) % d) ∨ x = (a + b) + (b + jk ((k + 1) % d)) := hx
            have hxy' : x = y := hxy
            rcases hxb with hxb | hxb <;> rcases hyb with hyb | hyb | hyb <;> omega
        · simp only [List.mem_singleton] at hx
          have hxge : 2 * (a + b) ≤ x := by omega
          have hyb : y = (a + b) + (a + jk ((k + 1) % d)) ∨
              y = (a + b) + (2 * a + jk ((k + 1) % d)) ∨
              y = (a + b) + (a + jk ((k + 1) % d) - d) := by
            by_cases hj2'' : jk ((k + 1) % d) < 2 * d - a
            · unfold segA at hy
              rw [if_pos hj2''] at hy
              simp only [List.mem_singleton] at hy
              exact Or.inl hy
            · unfold segA at hy
              rw [if_neg hj2''] at hy
              simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hy
              exact hy
          omega
      by_cases hj2 : jk ((k + 1) % d) < 2 * d - a
      · unfold segA at hy
        rw [if_pos hj2] at hy
        simp only [List.mem_singleton] at hy
        omega
      · unfold segA at hy
        rw [if_neg hj2] at hy
        simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hy
        have hyge : S ≤ y := by
          rcases hy with rfl | rfl | rfl <;> omega
        omega
  have hp_of_pos_value : ∀ x, x < S → posOf S u (omegaOf S a (posOf S u x)) = posOf S u x := by
    intro x hx
    exact posOf_omegaOf_eq hSpos hua (posOf_lt hSpos)
  have hsucc_surj : ∀ k, k < d → ∃ k', k' < d ∧ (k' + 1) % d = k := by
    intro k hk
    by_cases hk0 : k = 0
    · refine ⟨d - 1, by omega, ?_⟩
      subst hk0
      have e : d - 1 + 1 = d := by omega
      rw [e, Nat.mod_self]
    · refine ⟨k - 1, by omega, ?_⟩
      have e1 : k - 1 + 1 = k := by omega
      rw [e1, Nat.mod_eq_of_lt hk]
  have hsucc_inj : ∀ k₁ k₂, k₁ < d → k₂ < d → (k₁ + 1) % d = (k₂ + 1) % d → k₁ = k₂ := by
    intro k₁ k₂ hk1 hk2 heq
    by_cases hc1 : k₁ + 1 < d
    · by_cases hc2 : k₂ + 1 < d
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at heq
        omega
      · have hk2d : k₂ = d - 1 := by omega
        subst hk2d
        have e : (d - 1 + 1) % d = 0 := by
          have e1 : d - 1 + 1 = d := by omega
          rw [e1, Nat.mod_self]
        rw [Nat.mod_eq_of_lt hc1, e] at heq
        omega
    · have hk1d : k₁ = d - 1 := by omega
      subst hk1d
      by_cases hc2 : k₂ + 1 < d
      · have e : (d - 1 + 1) % d = 0 := by
          have e1 : d - 1 + 1 = d := by omega
          rw [e1, Nat.mod_self]
        rw [e, Nat.mod_eq_of_lt hc2] at heq
        omega
      · have hk2d : k₂ = d - 1 := by omega
        omega
  have hrow1_disj : ∀ k₁ k₂, k₁ < d → k₂ < d → k₁ ≠ k₂ →
      ∀ v, v ∈ segP (a + b) b (jk ((k₁ + 1) % d)) →
        v ∉ segP (a + b) b (jk ((k₂ + 1) % d)) ∧
        v ∉ ([2 * (a + b) + jk ((k₁ + 1) % d)] : List ℕ) ∧
        v ∉ segA (a + b) a b d (jk ((k₁ + 1) % d)) := by
    intro k₁ k₂ hk1 hk2 hne v hv
    have hk1' : (k₁ + 1) % d < d := Nat.mod_lt _ hdpos
    have hk2' : (k₂ + 1) % d < d := Nat.mod_lt _ hdpos
    have hjp1 := hjk_lt' _ hk1'
    have hjp2 := hjk_lt' _ hk2'
    have hSeq : S = a + b := rfl
    have hbd2 : b = a + d := hb_eq
    refine ⟨?_, ?_, ?_⟩
    · intro hv2
      have h1 : v = S + jk ((k₁ + 1) % d) ∨ v = S + (b + jk ((k₁ + 1) % d)) := by
        unfold segP at hv
        simpa using hv
      have h2 : v = S + jk ((k₂ + 1) % d) ∨ v = S + (b + jk ((k₂ + 1) % d)) := by
        unfold segP at hv2
        simpa using hv2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have hjeq : jk ((k₁ + 1) % d) = jk ((k₂ + 1) % d) := by omega
        have hsucc := hjk_inj _ _ hk1' hk2' hjeq
        have hkeq := hsucc_inj k₁ k₂ hk1 hk2 hsucc
        exact hne hkeq
      · omega
      · omega
      · have hjeq : jk ((k₁ + 1) % d) = jk ((k₂ + 1) % d) := by omega
        have hsucc := hjk_inj _ _ hk1' hk2' hjeq
        have hkeq := hsucc_inj k₁ k₂ hk1 hk2 hsucc
        exact hne hkeq
    · intro hv2
      have h1 : v = S + jk ((k₁ + 1) % d) ∨ v = S + (b + jk ((k₁ + 1) % d)) := by
        unfold segP at hv
        simpa using hv
      simp only [List.mem_singleton] at hv2
      rcases h1 with h1 | h1 <;> omega
    · intro hv2
      have h1 : v = S + jk ((k₁ + 1) % d) ∨ v = S + (b + jk ((k₁ + 1) % d)) := by
        unfold segP at hv
        simpa using hv
      have h2 : v = S + (a + jk ((k₁ + 1) % d)) ∨ v = S + (2 * a + jk ((k₁ + 1) % d)) ∨
          v = S + (a + jk ((k₁ + 1) % d) - d) := by
        by_cases hj2 : jk ((k₁ + 1) % d) < 2 * d - a
        · unfold segA at hv2
          rw [if_pos hj2] at hv2
          simp only [List.mem_singleton] at hv2
          exact Or.inl hv2
        · unfold segA at hv2
          rw [if_neg hj2] at hv2
          simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hv2
          rcases hv2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
  have hblock_disj : ∀ k₁ k₂, k₁ < d → k₂ < d → k₁ ≠ k₂ →
      List.Disjoint (blockVals a b u Dk jk gapk d k₁) (blockVals a b u Dk jk gapk d k₂) := by
    intro k₁ k₂ hk1 hk2 hne
    rw [List.disjoint_left]
    intro v hv1 hv2
    have hk1' : (k₁ + 1) % d < d := Nat.mod_lt _ hdpos
    have hk2' : (k₂ + 1) % d < d := Nat.mod_lt _ hdpos
    have hjp1 := hjk_lt' _ hk1'
    have hjp2 := hjk_lt' _ hk2'
    have hSeq : S = a + b := rfl
    have hbd2 : b = a + d := hb_eq
    have hjkne : jk ((k₁ + 1) % d) ≠ jk ((k₂ + 1) % d) := by
      intro heq
      have hsucc := hjk_inj _ _ hk1' hk2' heq
      exact hne (hsucc_inj k₁ k₂ hk1 hk2 hsucc)
    have hseg01 : ∀ w ∈ seg0Vals (a + b) a (Dk k₁) (gapk k₁), w < a + b := by
      intro w hw
      obtain ⟨s, _hs, rfl⟩ : ∃ s ∈ List.range (gapk k₁), omegaOf (a + b) a (Dk k₁ + 1 + s) = w := by
        have hw2 : w ∈ (List.range (gapk k₁)).map (fun s => omegaOf (a + b) a (Dk k₁ + 1 + s)) := hw
        exact List.mem_map.mp hw2
      exact omegaOf_lt hSpos
    have hseg02 : ∀ w ∈ seg0Vals (a + b) a (Dk k₂) (gapk k₂), w < a + b := by
      intro w hw
      obtain ⟨s, _hs, rfl⟩ : ∃ s ∈ List.range (gapk k₂), omegaOf (a + b) a (Dk k₂ + 1 + s) = w := by
        have hw2 : w ∈ (List.range (gapk k₂)).map (fun s => omegaOf (a + b) a (Dk k₂ + 1 + s)) := hw
        exact List.mem_map.mp hw2
      exact omegaOf_lt hSpos
    by_cases hjA1 : jk ((k₁ + 1) % d) < 2 * d - a <;>
      by_cases hjA2 : jk ((k₂ + 1) % d) < 2 * d - a

    · have hv1eq : v ∈ seg0Vals (a + b) a (Dk k₁) (gapk k₁) ∨ v = (a + b) + jk ((k₁ + 1) % d) ∨ v = (a + b) + (b + jk ((k₁ + 1) % d)) ∨ v = 2 * (a + b) + jk ((k₁ + 1) % d) ∨ v = (a + b) + (a + jk ((k₁ + 1) % d)) := by
        rw [blockVals] at hv1
        unfold segP at hv1
        simp only [segA, hjA1, if_true, List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false] at hv1
        rcases hv1 with ((hv1|(hv1|hv1))|hv1)|hv1
        · exact Or.inl hv1
        · exact Or.inr (Or.inl hv1)
        · exact Or.inr (Or.inr (Or.inl hv1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hv1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hv1)))
      have hv2eq : v ∈ seg0Vals (a + b) a (Dk k₂) (gapk k₂) ∨ v = (a + b) + jk ((k₂ + 1) % d) ∨ v = (a + b) + (b + jk ((k₂ + 1) % d)) ∨ v = 2 * (a + b) + jk ((k₂ + 1) % d) ∨ v = (a + b) + (a + jk ((k₂ + 1) % d)) := by
        rw [blockVals] at hv2
        unfold segP at hv2
        simp only [segA, hjA2, if_true, List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false] at hv2
        rcases hv2 with ((hv2|(hv2|hv2))|hv2)|hv2
        · exact Or.inl hv2
        · exact Or.inr (Or.inl hv2)
        · exact Or.inr (Or.inr (Or.inl hv2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hv2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hv2)))
      rcases hv1eq with h1 | h1 | h1 | h1 | h1 <;> rcases hv2eq with h2 | h2 | h2 | h2 | h2
      · rcases lt_trichotomy k₁ k₂ with h | h | h
        · exact hseg0_disj k₁ k₂ hk1 hk2 h v h1 h2
        · exact hne h
        · exact hseg0_disj k₂ k₁ hk2 hk1 h v h2 h1
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
    · have hv1eq : v ∈ seg0Vals (a + b) a (Dk k₁) (gapk k₁) ∨ v = (a + b) + jk ((k₁ + 1) % d) ∨ v = (a + b) + (b + jk ((k₁ + 1) % d)) ∨ v = 2 * (a + b) + jk ((k₁ + 1) % d) ∨ v = (a + b) + (a + jk ((k₁ + 1) % d)) := by
        rw [blockVals] at hv1
        unfold segP at hv1
        simp only [segA, hjA1, if_true, List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false] at hv1
        rcases hv1 with ((hv1|(hv1|hv1))|hv1)|hv1
        · exact Or.inl hv1
        · exact Or.inr (Or.inl hv1)
        · exact Or.inr (Or.inr (Or.inl hv1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hv1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hv1)))
      have hv2eq : v ∈ seg0Vals (a + b) a (Dk k₂) (gapk k₂) ∨ v = (a + b) + jk ((k₂ + 1) % d) ∨ v = (a + b) + (b + jk ((k₂ + 1) % d)) ∨ v = 2 * (a + b) + jk ((k₂ + 1) % d) ∨ v = (a + b) + (a + jk ((k₂ + 1) % d)) ∨ v = (a + b) + (2 * a + jk ((k₂ + 1) % d)) ∨ v = (a + b) + (a + jk ((k₂ + 1) % d) - d) := by
        rw [blockVals] at hv2
        unfold segP at hv2
        simp only [segA, hjA2, if_false, List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false] at hv2
        rcases hv2 with ((hv2|(hv2|hv2))|hv2)|(hv2|(hv2|hv2))
        · exact Or.inl hv2
        · exact Or.inr (Or.inl hv2)
        · exact Or.inr (Or.inr (Or.inl hv2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hv2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv2)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv2)))))
      rcases hv1eq with h1 | h1 | h1 | h1 | h1 <;> rcases hv2eq with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · rcases lt_trichotomy k₁ k₂ with h | h | h
        · exact hseg0_disj k₁ k₂ hk1 hk2 h v h1 h2
        · exact hne h
        · exact hseg0_disj k₂ k₁ hk2 hk1 h v h2 h1
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · -- combo
      have hv1eq : v ∈ seg0Vals (a + b) a (Dk k₁) (gapk k₁) ∨ v = (a + b) + jk ((k₁ + 1) % d) ∨ v = (a + b) + (b + jk ((k₁ + 1) % d)) ∨ v = 2 * (a + b) + jk ((k₁ + 1) % d) ∨ v = (a + b) + (a + jk ((k₁ + 1) % d)) ∨ v = (a + b) + (2 * a + jk ((k₁ + 1) % d)) ∨ v = (a + b) + (a + jk ((k₁ + 1) % d) - d) := by
        rw [blockVals] at hv1
        unfold segP at hv1
        simp only [segA, hjA1, if_false, List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false] at hv1
        rcases hv1 with ((hv1|(hv1|hv1))|hv1)|(hv1|(hv1|hv1))
        · exact Or.inl hv1
        · exact Or.inr (Or.inl hv1)
        · exact Or.inr (Or.inr (Or.inl hv1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hv1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv1)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv1)))))
      have hv2eq : v ∈ seg0Vals (a + b) a (Dk k₂) (gapk k₂) ∨ v = (a + b) + jk ((k₂ + 1) % d) ∨ v = (a + b) + (b + jk ((k₂ + 1) % d)) ∨ v = 2 * (a + b) + jk ((k₂ + 1) % d) ∨ v = (a + b) + (a + jk ((k₂ + 1) % d)) := by
        rw [blockVals] at hv2
        unfold segP at hv2
        simp only [segA, hjA2, if_true, List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false] at hv2
        rcases hv2 with ((hv2|(hv2|hv2))|hv2)|hv2
        · exact Or.inl hv2
        · exact Or.inr (Or.inl hv2)
        · exact Or.inr (Or.inr (Or.inl hv2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hv2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hv2)))
      rcases hv1eq with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hv2eq with h2 | h2 | h2 | h2 | h2
      · rcases lt_trichotomy k₁ k₂ with h | h | h
        · exact hseg0_disj k₁ k₂ hk1 hk2 h v h1 h2
        · exact hne h
        · exact hseg0_disj k₂ k₁ hk2 hk1 h v h2 h1
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
    · -- combo
      have hv1eq : v ∈ seg0Vals (a + b) a (Dk k₁) (gapk k₁) ∨ v = (a + b) + jk ((k₁ + 1) % d) ∨ v = (a + b) + (b + jk ((k₁ + 1) % d)) ∨ v = 2 * (a + b) + jk ((k₁ + 1) % d) ∨ v = (a + b) + (a + jk ((k₁ + 1) % d)) ∨ v = (a + b) + (2 * a + jk ((k₁ + 1) % d)) ∨ v = (a + b) + (a + jk ((k₁ + 1) % d) - d) := by
        rw [blockVals] at hv1
        unfold segP at hv1
        simp only [segA, hjA1, if_false, List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false] at hv1
        rcases hv1 with ((hv1|(hv1|hv1))|hv1)|(hv1|(hv1|hv1))
        · exact Or.inl hv1
        · exact Or.inr (Or.inl hv1)
        · exact Or.inr (Or.inr (Or.inl hv1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hv1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv1)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv1)))))
      have hv2eq : v ∈ seg0Vals (a + b) a (Dk k₂) (gapk k₂) ∨ v = (a + b) + jk ((k₂ + 1) % d) ∨ v = (a + b) + (b + jk ((k₂ + 1) % d)) ∨ v = 2 * (a + b) + jk ((k₂ + 1) % d) ∨ v = (a + b) + (a + jk ((k₂ + 1) % d)) ∨ v = (a + b) + (2 * a + jk ((k₂ + 1) % d)) ∨ v = (a + b) + (a + jk ((k₂ + 1) % d) - d) := by
        rw [blockVals] at hv2
        unfold segP at hv2
        simp only [segA, hjA2, if_false, List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false] at hv2
        rcases hv2 with ((hv2|(hv2|hv2))|hv2)|(hv2|(hv2|hv2))
        · exact Or.inl hv2
        · exact Or.inr (Or.inl hv2)
        · exact Or.inr (Or.inr (Or.inl hv2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hv2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv2)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv2)))))
      rcases hv1eq with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hv2eq with h2 | h2 | h2 | h2 | h2 | h2 | h2
      · rcases lt_trichotomy k₁ k₂ with h | h | h
        · exact hseg0_disj k₁ k₂ hk1 hk2 h v h1 h2
        · exact hne h
        · exact hseg0_disj k₂ k₁ hk2 hk1 h v h2 h1
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg01 v h1
        omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hvlt : v < a + b := hseg02 v h2
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega

  have htour_nodup : tourVals.Nodup := by
    rw [htour]
    rw [List.nodup_flatMap]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [List.mem_range] at hx
      exact hblock_nodup x hx
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [Function.onFun]
      have hi' : i < d := by simpa using hi
      have hj' : j < d := by simpa using hj
      have e1 : (List.range d)[i]'hi = i := List.getElem_range hi
      have e2 : (List.range d)[j]'hj = j := List.getElem_range hj
      rw [e1, e2]
      exact hblock_disj i j hi' hj' (by omega)
  have hblock_length : ∀ k, k < d →
      (blockVals a b u Dk jk gapk d k).length = gapk k + 2 + 1 +
        (segA (a + b) a b d (jk ((k + 1) % d))).length := by
    intro k hk
    rw [blockVals]
    simp only [List.length_append, List.length_singleton]
    have h1 : (seg0Vals (a + b) a (Dk k) (gapk k)).length = gapk k := by
      unfold seg0Vals
      simp only [List.length_map, List.length_range]
    have h2 : (segP (a + b) b (jk ((k + 1) % d))).length = 2 := by
      unfold segP
      simp
    omega
  have hperm_jk : ∀ f : ℕ → ℕ, ((List.range d).map (fun k => f (jk ((k + 1) % d)))).sum =
      ((List.range d).map (fun k => f (jk k))).sum := by
    intro f
    have hperm : (List.range d).map (fun k => jk ((k + 1) % d)) ≈ (List.range d).map jk := by
      refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
      · apply List.Nodup.map_on _ List.nodup_range
        intro x hx y hy hxy
        rw [List.mem_range] at hx hy
        have hx' : (x + 1) % d < d := Nat.mod_lt _ hdpos
        have hy' : (y + 1) % d < d := Nat.mod_lt _ hdpos
        have h1 := hjk_inj _ _ hx' hy' hxy
        by_cases hc1 : x + 1 < d
        · by_cases hc2 : y + 1 < d
          · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h1
            omega
          · have hyd : y = d - 1 := by omega
            subst hyd
            have e : (d - 1 + 1) % d = 0 := by
              have e1 : d - 1 + 1 = d := by omega
              rw [e1, Nat.mod_self]
            rw [Nat.mod_eq_of_lt hc1, e] at h1
            omega
        · have hxd : x = d - 1 := by omega
          subst hxd
          by_cases hc2 : y + 1 < d
          · have e : (d - 1 + 1) % d = 0 := by
              have e1 : d - 1 + 1 = d := by omega
              rw [e1, Nat.mod_self]
            rw [e, Nat.mod_eq_of_lt hc2] at h1
            omega
          · have hyd : y = d - 1 := by omega
            omega
      · apply List.Nodup.map_on _ List.nodup_range
        intro x hx y hy hxy
        rw [List.mem_range] at hx hy
        exact hjk_inj x y hx hy hxy
      · intro j
        constructor
        · intro hj
          rw [List.mem_map] at hj ⊢
          obtain ⟨x, hx, hxe⟩ := hj
          rw [List.mem_range] at hx
          exact ⟨(x + 1) % d, List.mem_range.mpr (Nat.mod_lt _ hdpos), hxe⟩
        · intro hj
          rw [List.mem_map] at hj ⊢
          obtain ⟨x, hx, hxe⟩ := hj
          rw [List.mem_range] at hx
          obtain ⟨k', hk', hk'e⟩ := hsucc_surj x hx
          exact ⟨k', List.mem_range.mpr hk', by rw [hk'e]; exact hxe⟩
    have hsum := hperm.sum_eq
    have e1 : ((List.range d).map (fun k => f (jk ((k + 1) % d)))).sum =
        (((List.range d).map (fun k => jk ((k + 1) % d))).map f).sum := by
      rw [List.map_map]
      rfl
    have e2 : ((List.range d).map (fun k => f (jk k))).sum =
        (((List.range d).map jk).map f).sum := by
      rw [List.map_map]
      rfl
    rw [e1, e2, (hperm.map f).sum_eq]
  have htour_length : tourVals.length = 2 * S + d := by
    rw [htour, List.length_flatMap]
    have hSeq2 : S = a + b := rfl
    have hbd3 : b = a + d := hb_eq
    have hsegAlen : ∀ j, (segA (a + b) a b d j).length = if j < 2 * d - a then 1 else 3 := by
      intro j
      unfold segA
      by_cases hj : j < 2 * d - a <;> simp [hj]
    have hperm_range : (List.range d).map jk ≈ List.range d := by
      refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
      · exact List.Nodup.map_on (fun x hx y hy hxy =>
          hjk_inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy) List.nodup_range
      · intro x
        constructor
        · intro hx
          rw [List.mem_map] at hx
          obtain ⟨k, hk, rfl⟩ := hx
          rw [List.mem_range] at hk
          exact List.mem_range.mpr (hjk_lt' k hk)
        · intro hx
          rw [List.mem_range] at hx
          obtain ⟨k, hk, hkx⟩ := hjk_surj x hx
          exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, hkx⟩
    have hcount : ∀ m, ((List.range m).map (fun j => if j < 2 * d - a then 1 else 3)).sum =
        min m (2 * d - a) + 3 * (m - min m (2 * d - a)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.sum_range_succ, ih]
        by_cases hm : m < 2 * d - a
        · rw [if_pos hm]
          have e1 : min m (2 * d - a) = m := Nat.min_eq_left (le_of_lt hm)
          have e2 : min (m + 1) (2 * d - a) = m + 1 := Nat.min_eq_left hm
          rw [e1, e2]
          omega
        · rw [if_neg hm]
          have hle : 2 * d - a ≤ m := by omega
          have e1 : min m (2 * d - a) = 2 * d - a := Nat.min_eq_right hle
          have e2 : min (m + 1) (2 * d - a) = 2 * d - a :=
            Nat.min_eq_right (le_trans hle (Nat.le_succ m))
          rw [e1, e2]
          omega
    have hsegAsum : ((List.range d).map (fun j => (segA (a + b) a b d j).length)).sum = 2 * a - d := by
      have e : (List.map (fun j => (segA (a + b) a b d j).length) (List.range d)) =
          (List.map (fun j => if j < 2 * d - a then 1 else 3) (List.range d)) :=
        List.map_congr_left (fun j _ => hsegAlen j)
      rw [e, hcount d]
      have hmin : min d (2 * d - a) = 2 * d - a := Nat.min_eq_right (by omega)
      rw [hmin]
      omega
    have hlenmap : (List.map (fun k => (blockVals a b u Dk jk gapk d k).length) (List.range d)) =
        (List.map (fun k => gapk k + (3 + (segA (a + b) a b d (jk ((k + 1) % d))).length)) (List.range d)) := by
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      have h := hblock_length k hk
      omega
    rw [hlenmap, List.sum_map_add, List.sum_map_add]
    have hconst : ((List.range d).map (fun _ => 3)).sum = 3 * d := by
      induction d with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih]
        omega
    have hsegAsucc : ((List.range d).map (fun k => (segA (a + b) a b d (jk ((k + 1) % d))).length)).sum =
        2 * a - d := by
      have h1 := hperm_jk (fun j => (segA (a + b) a b d j).length)
      rw [h1]
      have e : ((List.range d).map (fun k => (segA (a + b) a b d (jk k)).length)) =
          (((List.range d).map jk).map (fun j => (segA (a + b) a b d j).length)) := by
        rw [List.map_map]
        rfl
      rw [e, (hperm_range.map _).sum_eq]
      exact hsegAsum
    rw [hsum_gapk, hconst, hsegAsucc]
    omega
  have hgetLast_append_r : ∀ {l₁ l₂ : List ℕ}, l₂ ≠ [] → (l₁ ++ l₂).getLast? = l₂.getLast? := by
    intro l₁ l₂ h
    rw [List.getLast?_append_of_ne_nil]
    simp [h]
  have hhead_append_l : ∀ {l₁ l₂ : List ℕ}, l₁ ≠ [] → (l₁ ++ l₂).head? = l₁.head? :=
    fun h => List.head?_append_of_ne_nil _ h
  have hflat_getLast : ∀ {f : ℕ → List ℕ} {Q : ℕ}, 0 < Q → f (Q - 1) ≠ [] →
      ((List.range Q).flatMap f).getLast? = (f (Q - 1)).getLast? := by
    intro f Q hQ hne
    have hQ1 : Q = (Q - 1) + 1 := by omega
    conv_lhs => rw [hQ1, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    exact hgetLast_append_r hne
  have hflat_head : ∀ {f : ℕ → List ℕ} {Q : ℕ}, 0 < Q → f 0 ≠ [] →
      ((List.range Q).flatMap f).head? = (f 0).head? := by
    intro f Q hQ hne
    induction Q with
    | zero => omega
    | succ Q ih =>
      by_cases hQ0 : Q = 0
      · subst hQ0
        simp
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
        have ih' := ih (by omega)
        rw [hhead_append_l hne', ih']
  have hblock0_ne : ∀ k, k < d → blockVals a b u Dk jk gapk d k ≠ [] := by
    intro k hk hempty
    have hmem : omegaOf (a + b) a (Dk k + 1) ∈ blockVals a b u Dk jk gapk d k := by
      rw [blockVals]
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      unfold seg0Vals
      rw [List.mem_map]
      exact ⟨0, List.mem_range.mpr (hgapk_pos k hk), by simp⟩
    rw [hempty] at hmem
    simp at hmem
  have htour_head : tourVals.head? = some (omegaOf S a (Dk 0 + 1)) := by
    rw [htour, hflat_head hdpos (hblock0_ne 0 hdpos), hblock_head 0 hdpos]
  have htour_getLast : tourVals.getLast? =
      some (if jk 0 < 2 * d - a then S + (a + jk 0) else S + (a + jk 0 - d)) := by
    have hne : blockVals a b u Dk jk gapk d (d - 1) ≠ [] := hblock0_ne (d - 1) (by omega)
    rw [htour, hflat_getLast hdpos hne, hblock_last (d - 1) (by omega)]
    have hmod : (d - 1 + 1) % d = 0 := by
      have e : d - 1 + 1 = d := by omega
      rw [e, Nat.mod_self]
    rw [hmod]
  have htour_ne : tourVals ≠ [] := by
    intro hempty
    rw [hempty] at htour_head
    simp at htour_head
  have hclose_val : valRel2 a b (if jk 0 < 2 * d - a then S + (a + jk 0) else S + (a + jk 0 - d))
      (omegaOf S a (Dk 0 + 1)) := by
    have hSeq : S = a + b := rfl
    have hbd4 : b = a + d := hb_eq
    unfold valRel2
    have e2 : omegaOf S a (Dk 0 + 1) = 2 * a + jk 0 := by
      have hlt : 2 * a + jk 0 < S := by
        have hj0 := hjk_lt' 0 hdpos
        omega
      have hmod : (Dk 0 + 1) * a ≡ 2 * a + jk 0 [MOD S] := by
        have hm1 : (Dk 0 + 1) * a = Dk 0 * a + a := by ring
        have hbp : Dk 0 * a ≡ a + jk 0 [MOD S] := by
          have h1 := homega_bp 0 hdpos
          unfold omegaOf at h1
          have hlt1 : a + jk 0 < S := hbS _ (hjk_lt' 0 hdpos)
          rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1]
          exact h1
        calc (Dk 0 + 1) * a = Dk 0 * a + a := hm1
          _ ≡ (a + jk 0) + a [MOD S] := Nat.ModEq.add_right a hbp
          _ = 2 * a + jk 0 := by ring
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    rw [e2]
    by_cases hj : jk 0 < 2 * d - a
    · rw [if_pos hj]
      right; right; right
      omega
    · rw [if_neg hj]
      right; left
      have hle : d ≤ a + jk 0 := by
        have := hjk_lt' 0 hdpos
        omega
      omega
  -- assembly
  set tourList : List (Fin (2 * S + d)) :=
    tourVals.pmap (fun v hv => (⟨v, hv⟩ : Fin (2 * S + d))) (fun v hv => htour_bound v (by
      have hv2 : v ∈ tourVals := hv
      exact hv2)) with hlist
  have hne_list : tourList ≠ [] := by
    intro hempty
    have hlen := congrArg List.length hempty
    simp only [hlist, List.length_pmap, List.length_nil] at hlen
    have h2 : tourVals.length = 2 * S + d := htour_length
    rw [h2] at hlen
    omega
  have hchain_list : tourList.IsChain (piGraph a b (2 * S + d)).Adj :=
    chain_pmap_fin_gen2 (by omega) hab htour_chain htour_bound
  have hclose_list : (piGraph a b (2 * S + d)).Adj (tourList.getLast hne_list) (tourList.head hne_list) := by
    refine adj_of_valRel2_gen ?_ ?_
    · have h1 := getLast_pmap_fin_val_gen tourVals htour_bound htour_ne hne_list
      have h2 := head_pmap_fin_val_gen tourVals htour_bound htour_ne hne_list
      have hgl : tourVals.getLast htour_ne =
          (if jk 0 < 2 * d - a then S + (a + jk 0) else S + (a + jk 0 - d)) := by
        have h1' := List.getLast?_eq_some_getLast htour_ne
        rw [htour_getLast] at h1'
        exact Option.some.inj h1'.symm
      have hhd : tourVals.head htour_ne = omegaOf S a (Dk 0 + 1) := by
        have h2' := List.head?_eq_some_head htour_ne
        rw [htour_head] at h2'
        exact Option.some.inj h2'.symm
      rw [hgl] at h1
      rw [hhd] at h2
      show valRel2 a b (tourList.getLast hne_list).val (tourList.head hne_list).val
      have e1 : (tourList.getLast hne_list).val =
          (if jk 0 < 2 * d - a then S + (a + jk 0) else S + (a + jk 0 - d)) := h1
      have e2 : (tourList.head hne_list).val = omegaOf S a (Dk 0 + 1) := h2
      rw [e1, e2]
      exact hclose_val
    · have h1 := getLast_pmap_fin_val_gen tourVals htour_bound htour_ne hne_list
      have h2 := head_pmap_fin_val_gen tourVals htour_bound htour_ne hne_list
      have hgl : tourVals.getLast htour_ne =
          (if jk 0 < 2 * d - a then S + (a + jk 0) else S + (a + jk 0 - d)) := by
        have h1' := List.getLast?_eq_some_getLast htour_ne
        rw [htour_getLast] at h1'
        exact Option.some.inj h1'.symm
      have hhd : tourVals.head htour_ne = omegaOf S a (Dk 0 + 1) := by
        have h2' := List.head?_eq_some_head htour_ne
        rw [htour_head] at h2'
        exact Option.some.inj h2'.symm
      rw [hgl] at h1
      rw [hhd] at h2
      have e1 : (tourList.getLast hne_list).val =
          (if jk 0 < 2 * d - a then S + (a + jk 0) else S + (a + jk 0 - d)) := h1
      have e2 : (tourList.head hne_list).val = omegaOf S a (Dk 0 + 1) := h2
      rw [e1, e2]
      intro heq
      have hj0 : jk 0 < d := hjk_lt' 0 hdpos
      by_cases hj : jk 0 < 2 * d - a
      · rw [if_pos hj] at heq
        have hlt : omegaOf S a (Dk 0 + 1) < S := omegaOf_lt hSpos
        have hSeq : S = a + b := rfl
        omega
      · rw [if_neg hj] at heq
        have hlt : omegaOf S a (Dk 0 + 1) < S := omegaOf_lt hSpos
        have hSeq : S = a + b := rfl
        have hbd5 : b = a + d := hb_eq
        have hle2 : d ≤ a + jk 0 := by omega
        omega
  have hnodup_list : tourList.Nodup := nodup_pmap_fin_gen htour_nodup htour_bound
  have hlen_list : tourList.length = 2 * S + d := by
    rw [hlist, List.length_pmap]
    exact htour_length
  exact ⟨_, isTour_of_listCycle hne_list hchain_list hclose_list hnodup_list hlen_list (by omega)⟩

/-- The upper bound from the tour. -/
theorem muDiv_le_alpha2 (a b : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hd : 2 ≤ b - a) (hα : b / (b - a) = 2) :
    muDiv a b ≤ ((2 * (a + b) + (b - a) : ℕ) : WithTop ℕ) := by
  obtain ⟨E, hE⟩ := exists_tour_alpha2 a b hab hb2 hcop hd hα
  refine muDiv_le_of_tour (n := 2 * (a + b) + (b - a)) (E := E) (by omega) ?_ hE
  intro hdvd
  have hdvd2 : (a + b) ∣ 2 * (a + b) := Dvd.intro 2 (by ring)
  have hsub := Nat.dvd_sub hdvd hdvd2
  have h3 : 2 * (a + b) + (b - a) - 2 * (a + b) = b - a := by omega
  rw [h3] at hsub
  have hle := Nat.le_of_dvd (by omega : 0 < b - a) hsub
  have hlt : b - a < a + b := by omega
  omega

end Leaper
