import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
Counting strictly increasing position tuples `idx : Fin k → Fin n` that
respect an adjacency mask, classified by which of the last four positions
`n - 4, n - 3, n - 2, n - 1` are used. This supplies the counting input for
`LehmerChar_General`.

The mask is carried as a plain function `m : ℕ → Bool` (the value at `i` is
the gap between positions `i` and `i + 1`); `maskOf` converts a
`Fin (k - 1) → Bool` mask, and `respectsFin` is the condition
`Respects` of `LehmerChar_Basic`.

Head counts: `A m j p` is the number of strictly increasing tuples
`Fin j → Fin n` respecting `m` with all values `< p`; `E m j p` counts those
whose last value is exactly `p - 1`. Closed forms (for `j ≤ p`):
`A m j p = (p - j + b).choose b`, `E m j p = (p - j + b - 1).choose (b - 1)`
where `b = blocksBefore m j`.
-/

namespace LehmerHomomesy

open Finset

variable {m : ℕ → Bool} {n j k l p : ℕ}

/-- Number of blocks among the first `j` letters: `0` for `j = 0`, else
`1 + #{i < j - 1 | m i = false}`. -/
def blocksBefore (m : ℕ → Bool) (j : ℕ) : ℕ :=
  if j = 0 then 0
  else 1 + ((Finset.range (j - 1)).filter fun i => m i = false).card

lemma blocksBefore_zero (m : ℕ → Bool) : blocksBefore m 0 = 0 := by
  simp [blocksBefore]

lemma blocksBefore_pos {j : ℕ} (hj : 0 < j) : 1 ≤ blocksBefore m j := by
  have h2 : blocksBefore m j =
      1 + ((Finset.range (j - 1)).filter fun i => m i = false).card := by
    unfold blocksBefore
    rw [if_neg (show j ≠ 0 by omega)]
  rw [h2]
  omega

/-- The adjacency condition for `ℕ`-valued masks, in the exact form of
`Respects`. -/
def Resp (m : ℕ → Bool) {j n : ℕ} (idx : Fin j → Fin n) : Prop :=
  ∀ i : Fin (j - 1), m i.1 = true →
    (idx ⟨i.1 + 1, by have hi := i.2; omega⟩).1 = (idx ⟨i.1, by have hi := i.2; omega⟩).1 + 1

/-- The mask condition, for `adj : Fin (k - 1) → Bool`. -/
def respectsFin {k : ℕ} (adj : Fin (k - 1) → Bool) {n : ℕ} (idx : Fin k → Fin n) : Prop :=
  ∀ i : Fin (k - 1), adj i = true →
    (idx ⟨i.1 + 1, by have hi := i.2; omega⟩).1 = (idx ⟨i.1, by have hi := i.2; omega⟩).1 + 1

/-- Extend a `Fin (k - 1) → Bool` mask to `ℕ → Bool` (false beyond `k - 1`). -/
def maskOf {k : ℕ} (adj : Fin (k - 1) → Bool) : ℕ → Bool :=
  fun i => if h : i < k - 1 then adj ⟨i, h⟩ else false

lemma maskOf_apply {k : ℕ} (adj : Fin (k - 1) → Bool) {i : ℕ} (hi : i < k - 1) :
    maskOf adj i = adj ⟨i, hi⟩ := by
  simp [maskOf, hi]

lemma resp_maskOf_iff {k n : ℕ} (adj : Fin (k - 1) → Bool) (idx : Fin k → Fin n) :
    Resp (maskOf adj) idx ↔ respectsFin adj idx := by
  constructor
  · intro h i hi
    have h1 : maskOf adj i.1 = true := by rw [maskOf_apply adj i.2]; exact hi
    exact h i h1
  · intro h i hi
    have hi' : adj i = true := by
      have h2 : maskOf adj i.1 = true := hi
      rw [maskOf_apply adj i.2] at h2
      exact h2
    exact h i hi'

/-- Placements of `j` letters into positions `< p` (tuples valued in `Fin n`). -/
noncomputable def placeSet (m : ℕ → Bool) (j n p : ℕ) : Finset (Fin j → Fin n) := by
  classical
  exact Finset.univ.filter fun idx =>
    StrictMono idx ∧ Resp m idx ∧ ∀ a : Fin j, (idx a).1 < p

/-- `A_j(p)`: number of mask-respecting placements of `j` letters below `p`. -/
noncomputable def A (m : ℕ → Bool) (j n p : ℕ) : ℕ := (placeSet m j n p).card

/-- Placements whose last value is exactly `p - 1` (empty when `j = 0`). -/
noncomputable def Eset (m : ℕ → Bool) (j n p : ℕ) : Finset (Fin j → Fin n) :=
  (placeSet m j n p).filter fun idx => ∃ h : 0 < j, (idx ⟨j - 1, by omega⟩).1 = p - 1

/-- `E_j(p)`: placements counted by `Eset`. -/
noncomputable def E (m : ℕ → Bool) (j n p : ℕ) : ℕ := (Eset m j n p).card

lemma mem_placeSet {idx : Fin j → Fin n} :
    idx ∈ placeSet m j n p ↔
      StrictMono idx ∧ Resp m idx ∧ ∀ a : Fin j, (idx a).1 < p := by
  rw [placeSet]
  simp

lemma mem_Eset {idx : Fin j → Fin n} (hj : 0 < j) :
    idx ∈ Eset m j n p ↔ idx ∈ placeSet m j n p ∧ (idx ⟨j - 1, by omega⟩).1 = p - 1 := by
  simp only [Eset, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.choose_spec⟩, fun h => ⟨h.1, hj, h.2⟩⟩

/-- Gap inequality for strict mono tuples: values grow at least as fast as
indices. -/
lemma val_sub_le_aux {j n : ℕ} (f : Fin j → Fin n) (hf : StrictMono f) :
    ∀ d : ℕ, ∀ a b : Fin j, b.1 = a.1 + d →
      d ≤ (f b).1 - (f a).1 := by
  intro d
  induction d with
  | zero =>
    intro a b hb
    have hba : b = a := Fin.ext (by omega)
    subst hba
    simp
  | succ d ih =>
    intro a b hb
    have hb1 : 1 ≤ b.1 := by omega
    have hb2 : b.1 < j := b.2
    set b' : Fin j := ⟨b.1 - 1, by omega⟩ with hb'def
    have hb'val : b'.1 = a.1 + d := by
      have h1 : b'.1 = b.1 - 1 := rfl
      omega
    have hle := ih a b' hb'val
    have hstep : (f b').1 < (f b).1 := by
      apply hf
      have h2 : b'.1 < b.1 := by
        have h3 : b'.1 = b.1 - 1 := rfl
        omega
      exact h2
    have hb'1 : b'.1 = b.1 - 1 := rfl
    have hbra : a.1 ≤ b'.1 := by omega
    have hfa : (f a).1 ≤ (f b').1 := by
      by_cases he : a ≤ b'
      · exact hf.monotone he
      · have hba : b' < a := lt_of_not_ge he
        have h1 := hf hba
        have h2 : (f b').1 < (f a).1 := h1
        have h3 : b'.1 ≤ a.1 := le_of_lt hba
        omega
    omega

lemma val_sub_le {j n : ℕ} {f : Fin j → Fin n} (hf : StrictMono f)
    (a b : Fin j) (hab : a ≤ b) :
    b.1 - a.1 ≤ (f b).1 - (f a).1 :=
  val_sub_le_aux f hf (b.1 - a.1) a b (by have := hab; omega)

lemma placeSet_eq_empty_of_lt (h : p < j) : placeSet m j n p = ∅ := by
  ext idx
  simp only [Finset.notMem_empty, iff_false]
  intro hidx
  rw [mem_placeSet] at hidx
  obtain ⟨hmono, -, hb⟩ := hidx
  have hj : 0 < j := by omega
  have h1 := val_sub_le hmono ⟨0, hj⟩ ⟨j - 1, by omega⟩ (by
    show (0 : ℕ) ≤ j - 1; omega)
  have h2 := hb ⟨j - 1, by omega⟩
  simp only [] at h1
  omega

lemma A_zero (m : ℕ → Bool) (n p : ℕ) : A m 0 n p = 1 := by
  have h : placeSet m 0 n p = Finset.univ := by
    ext idx
    rw [mem_placeSet]
    simp only [Finset.mem_univ, iff_true]
    refine ⟨?_, ?_, ?_⟩
    · intro a b _
      exact Fin.elim0 a
    · intro i
      exact Fin.elim0 i
    · intro a
      exact Fin.elim0 a
  simp [A, h]

lemma E_zero (m : ℕ → Bool) (n p : ℕ) : E m 0 n p = 0 := by
  have h : Eset m 0 n p = ∅ := by
    ext idx
    simp [Eset]
  simp [E, h]

lemma E_le_A (m : ℕ → Bool) (j n p : ℕ) : E m j n p ≤ A m j n p :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma blocksBefore_succ (m : ℕ → Bool) {j : ℕ} (hj : 1 ≤ j) :
    blocksBefore m (j + 1) =
      blocksBefore m j + (if m (j - 1) = false then 1 else 0) := by
  have hrw : (j + 1) - 1 = (j - 1) + 1 := by omega
  have h1 : blocksBefore m (j + 1) =
      1 + ((Finset.range (j - 1 + 1)).filter fun i => m i = false).card := by
    unfold blocksBefore
    rw [if_neg (show j + 1 ≠ 0 by omega), hrw]
  have h2 : blocksBefore m j =
      1 + ((Finset.range (j - 1)).filter fun i => m i = false).card := by
    unfold blocksBefore
    rw [if_neg (show j ≠ 0 by omega)]
  rw [h1, h2, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
  by_cases h : m (j - 1) = false <;> simp [h] <;> omega

/-- `A_j(p) = A_j(p - 1) + E_j(p)`: split by whether the last letter sits at
`p - 1`. -/
lemma A_eq_A_pred_add_E (m : ℕ → Bool) (j n p : ℕ) :
    A m j n p = A m j n (p - 1) + E m j n p := by
  by_cases hj : j = 0
  · subst hj
    simp [A_zero, E_zero]
  · have hj0 : 0 < j := Nat.pos_of_ne_zero hj
    have hbound : ∀ idx : Fin j → Fin n, StrictMono idx →
        (∀ a : Fin j, (idx a).1 < p) → (idx ⟨j - 1, by omega⟩).1 ≠ p - 1 →
        ∀ a : Fin j, (idx a).1 < p - 1 := by
      intro idx hmono hb hne a
      have hlt : (idx ⟨j - 1, by omega⟩).1 < p - 1 := by
        have h1 := hb ⟨j - 1, by omega⟩
        omega
      have hle : idx a ≤ idx ⟨j - 1, by omega⟩ := by
        apply hmono.monotone
        show a.1 ≤ j - 1
        have := a.2
        omega
      have hle1 : (idx a).1 ≤ (idx ⟨j - 1, by omega⟩).1 := hle
      omega
    have hsplit : placeSet m j n p = placeSet m j n (p - 1) ∪ Eset m j n p := by
      ext idx
      simp only [Finset.mem_union, mem_placeSet, mem_Eset hj0]
      constructor
      · rintro ⟨hmono, hresp, hb⟩
        by_cases he : (idx ⟨j - 1, by omega⟩).1 = p - 1
        · exact Or.inr ⟨⟨hmono, hresp, hb⟩, he⟩
        · exact Or.inl ⟨hmono, hresp, hbound idx hmono hb he⟩
      · rintro (⟨hmono, hresp, hb⟩ | ⟨⟨hmono, hresp, hb⟩, -⟩)
        · exact ⟨hmono, hresp, fun a => lt_of_lt_of_le (hb a) (Nat.sub_le p 1)⟩
        · exact ⟨hmono, hresp, hb⟩
    have hdisj : Disjoint (placeSet m j n (p - 1)) (Eset m j n p) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      rw [mem_placeSet] at h1
      rw [mem_Eset hj0] at h2
      have hlt := h1.2.2 ⟨j - 1, by omega⟩
      omega
    unfold A E
    rw [hsplit, Finset.card_union_of_disjoint hdisj]

/-- `E_1(p) = 1` when `1 ≤ p ≤ n`: the unique one-letter placement ending
at `p - 1`. -/
lemma E_one (m : ℕ → Bool) {n p : ℕ} (hp0 : 1 ≤ p) (hpn : p ≤ n) :
    E m 1 n p = 1 := by
  have hset : Eset m 1 n p = {fun _ => ⟨p - 1, by have h1 := hp0; have h2 := hpn; omega⟩} := by
    ext idx
    simp only [mem_Eset (show 0 < 1 by norm_num), mem_placeSet, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, -, -⟩, hlast⟩
      funext a
      have ha : a = ⟨1 - 1, by omega⟩ := Fin.ext (by have := a.2; omega)
      rw [ha]
      exact Fin.ext hlast
    · intro h
      subst h
      refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
      · intro a b hab
        exfalso
        have ha := a.2
        have hb := b.2
        have hab1 : a.1 < b.1 := hab
        omega
      · intro i
        exact i.elim0
      · intro a
        show p - 1 < p
        omega
  simp [E, hset]

/-- One-step recurrence for `E`: dropping (or appending) the last letter.
`E_{j+1}(p) = E_j(p-1)` if the last gap is forced by the mask, else
`A_j(p-1)`. -/
lemma E_succ (m : ℕ → Bool) {j n p : ℕ} (hj : 1 ≤ j) (hp : 1 ≤ p) (hpn : p ≤ n) :
    E m (j + 1) n p =
      if m (j - 1) = true then E m j n (p - 1) else A m j n (p - 1) := by
  have key : ∀ T : Finset (Fin j → Fin n),
      (∀ θ : Fin j → Fin n, θ ∈ T ↔ θ ∈ placeSet m j n (p - 1) ∧
        (m (j - 1) = true → (θ ⟨j - 1, by omega⟩).1 = (p - 1) - 1)) →
      (Eset m (j + 1) n p).card = T.card := by
    intro T hT
    apply Finset.card_bij (fun idx _ => fun a : Fin j => idx a.castSucc)
    · -- prefix lies in T
      intro idx hidx
      rw [mem_Eset (show 0 < j + 1 by omega)] at hidx
      obtain ⟨hmem, hlast⟩ := hidx
      rw [mem_placeSet] at hmem
      obtain ⟨hmono, hresp, hb⟩ := hmem
      have hlast' : (idx ⟨j, by omega⟩).1 = p - 1 := hlast
      have hpre_last : ∀ a : Fin j, (idx a.castSucc).1 < p - 1 := by
        intro a
        have hlt : idx a.castSucc < idx ⟨j, by omega⟩ := by
          apply hmono
          show a.castSucc.1 < j
          simp only [Fin.val_castSucc]
          exact a.2
        have hlt1 : (idx a.castSucc).1 < (idx ⟨j, by omega⟩).1 := hlt
        omega
      rw [hT]
      refine ⟨?_, ?_⟩
      · rw [mem_placeSet]
        refine ⟨?_, ?_, hpre_last⟩
        · intro a b hab
          exact hmono hab
        · intro i hi
          have h2 := hresp ⟨i.1, by have hi2 := i.2; omega⟩ hi
          exact h2
      · intro hm
        have hgap := hresp ⟨j - 1, by omega⟩ hm
        have e1 : (⟨(j - 1) + 1, by omega⟩ : Fin (j + 1)) = ⟨j, by omega⟩ :=
          Fin.ext (by
            show (j - 1) + 1 = j
            omega)
        have h1 : (idx ⟨(j - 1) + 1, by omega⟩).1 =
            (idx ⟨j - 1, by omega⟩).1 + 1 := hgap
        rw [e1] at h1
        have h3 : (idx ⟨j, by omega⟩).1 = p - 1 := hlast'
        show ((fun a : Fin j => idx a.castSucc) ⟨j - 1, by omega⟩).1 = p - 1 - 1
        have ecast : ((fun a : Fin j => idx a.castSucc) ⟨j - 1, by omega⟩).1 =
            (idx ⟨j - 1, by omega⟩).1 := rfl
        omega
    · -- injective
      intro idx1 h1 idx2 h2 hpre
      rw [mem_Eset (show 0 < j + 1 by omega)] at h1 h2
      funext a
      by_cases ha : a.1 < j
      · have h1a := congrFun hpre ⟨a.1, ha⟩
        have he2 : (⟨a.1, ha⟩ : Fin j).castSucc = a := Fin.ext rfl
        rw [he2] at h1a
        exact h1a
      · have haj : a.1 = j := by have ha2 := a.2; omega
        have h2a : a = ⟨j, by omega⟩ := Fin.ext haj
        have e1 : (⟨j, by omega⟩ : Fin (j + 1)) = ⟨j + 1 - 1, by omega⟩ := rfl
        rw [h2a, e1]
        exact Fin.ext (by
          have h11 : (idx1 ⟨j + 1 - 1, by omega⟩).1 = p - 1 := h1.2
          have h22 : (idx2 ⟨j + 1 - 1, by omega⟩).1 = p - 1 := h2.2
          omega)
    · -- surjective
      intro θ hθ
      rw [hT] at hθ
      obtain ⟨hθmem, hθbd⟩ := hθ
      rw [mem_placeSet] at hθmem
      obtain ⟨θmono, θresp, θb⟩ := hθmem
      refine ⟨fun a => if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n), ?_, ?_⟩
      · rw [mem_Eset (show 0 < j + 1 by omega), mem_placeSet]
        have hlast_eq : (fun a : Fin (j + 1) =>
            if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n))
            ⟨(j + 1) - 1, by omega⟩ = ⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ := by
          show (if h : (⟨(j + 1) - 1, by omega⟩ : Fin (j + 1)).1 < j
              then θ ⟨(j + 1) - 1, by omega⟩
              else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n)) =
            ⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩
          have hnot : ¬ (⟨(j + 1) - 1, by omega⟩ : Fin (j + 1)).1 < j := by
            have h1 : (⟨(j + 1) - 1, by omega⟩ : Fin (j + 1)).1 = j + 1 - 1 := rfl
            have hj1 : 1 ≤ j := hj
            omega
          rw [dif_neg hnot]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro a b hab
          have hab1 : a.1 < b.1 := hab
          by_cases hb : b.1 < j
          · have ha : a.1 < j := by omega
            show (if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n)) <
              (if h : b.1 < j then θ ⟨b.1, by have hb2 := b.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n))
            rw [dif_pos ha, dif_pos hb]
            exact θmono (show (⟨a.1, by have ha2 := a.2; omega⟩ : Fin j) < ⟨b.1, by have hb2 := b.2; omega⟩ from hab1)
          · have hb1 : b.1 = j := by have := b.2; omega
            have ha : a.1 < j := by omega
            show (if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n)) <
              (if h : b.1 < j then θ ⟨b.1, by have hb2 := b.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n))
            rw [dif_pos ha, dif_neg hb]
            show (θ ⟨a.1, by have ha2 := a.2; omega⟩).1 < p - 1
            exact θb _
        · intro i hi
          have hi1 : i.1 < j := i.2
          have hival : (fun a : Fin (j + 1) =>
              if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n))
              ⟨i.1, by have hi2 := i.2; omega⟩ = θ ⟨i.1, by have hi2 := i.2; omega⟩ := by
            show (if h : (⟨i.1, by have hi2 := i.2; have hi3 := i.2; omega⟩ : Fin (j + 1)).1 < j then θ ⟨i.1, by have hi2 := i.2; omega⟩
              else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n)) = θ ⟨i.1, by have hi2 := i.2; omega⟩
            have hi1' : (⟨i.1, by have hi2 := i.2; have hi3 := i.2; omega⟩ : Fin (j + 1)).1 < j := by
              show i.1 < j
              exact i.2
            rw [dif_pos hi1']
          have hpn' : p ≤ n := hpn
          have hp' : 1 ≤ p := hp
          have hival1 : (fun a : Fin (j + 1) =>
              if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by omega⟩ : Fin n))
              ⟨i.1 + 1, by have hi2 := i.2; have hi3 := i.2; omega⟩ =
              if h : i.1 + 1 < j then θ ⟨i.1 + 1, h⟩ else (⟨p - 1, by omega⟩ : Fin n) := by
            by_cases hlt : i.1 + 1 < j
            · have hlt' : (⟨i.1 + 1, by have hi2 := i.2; have hi3 := i.2; omega⟩ : Fin (j + 1)).1 < j := by
                show i.1 + 1 < j
                exact hlt
              show (if h : (⟨i.1 + 1, by have hi2 := i.2; have hi3 := i.2; omega⟩ : Fin (j + 1)).1 < j
                  then θ ⟨i.1 + 1, by have hi2 := i.2; omega⟩ else (⟨p - 1, by omega⟩ : Fin n)) =
                (if h : i.1 + 1 < j then θ ⟨i.1 + 1, h⟩ else (⟨p - 1, by omega⟩ : Fin n))
              rw [dif_pos hlt']
            · have hlt' : ¬ (⟨i.1 + 1, by have hi2 := i.2; have hi3 := i.2; omega⟩ : Fin (j + 1)).1 < j := by
                show ¬ i.1 + 1 < j
                exact hlt
              show (if h : (⟨i.1 + 1, by have hi2 := i.2; have hi3 := i.2; omega⟩ : Fin (j + 1)).1 < j
                  then θ ⟨i.1 + 1, by have hi2 := i.2; omega⟩ else (⟨p - 1, by omega⟩ : Fin n)) =
                (if h : i.1 + 1 < j then θ ⟨i.1 + 1, h⟩ else (⟨p - 1, by omega⟩ : Fin n))
              rw [dif_neg hlt']
          rw [hival, hival1]
          by_cases hlt : i.1 + 1 < j
          · rw [dif_pos hlt]
            have h := θresp ⟨i.1, by have hi2 := i.2; omega⟩ hi
            have e1 : (⟨i.1 + 1, by have hi2 := i.2; omega⟩ : Fin j) = ⟨i.1 + 1, hlt⟩ := Fin.ext rfl
            rw [e1] at h
            exact h
          · rw [dif_neg hlt]
            have hi_eq : i.1 = j - 1 := by omega
            have hθlast := hθbd (by
              have : m (j - 1) = true := by rw [← hi_eq]; exact hi
              exact this)
            have hlt2 := θb ⟨j - 1, by omega⟩
            show (p - 1 : ℕ) = (θ ⟨i.1, by have hi2 := i.2; omega⟩).1 + 1
            have e3 : (⟨j - 1, by omega⟩ : Fin j) = ⟨i.1, by have hi2 := i.2; omega⟩ := Fin.ext (by rw [hi_eq])
            rw [e3] at hθlast hlt2
            omega
        · intro a
          by_cases ha : a.1 < j
          · show ((if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n))).1 < p
            rw [dif_pos ha]
            have h1 : (θ ⟨a.1, by have ha2 := a.2; omega⟩).1 < p - 1 := θb _
            omega
          · show ((if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n))).1 < p
            rw [dif_neg ha]
            show p - 1 < p
            omega
        · show ((fun a : Fin (j + 1) =>
              if h : a.1 < j then θ ⟨a.1, by have ha2 := a.2; omega⟩ else (⟨p - 1, by have h1 := hp; have h2 := hpn; omega⟩ : Fin n))
              ⟨j + 1 - 1, by omega⟩).1 = p - 1
          rw [hlast_eq]
      · funext a
        have hpn' : p ≤ n := hpn
        have hp' : 1 ≤ p := hp
        have hlast : (⟨p - 1, by omega⟩ : Fin n) = (⟨p - 1, by omega⟩ : Fin n) := rfl
        show (if h : a.castSucc.1 < j then θ ⟨a.castSucc.1, by have ha2 := a.2; omega⟩
          else (⟨p - 1, by omega⟩ : Fin n)) = θ a
        have h1 : (⟨a.castSucc.1, by
          have ha2 : a.1 < j := a.2
          have hvc : (a.castSucc).1 = a.1 := Fin.val_castSucc a
          omega⟩ : Fin j) = a := Fin.ext rfl
        have hc : a.castSucc.1 < j := by
          have h2 : a.castSucc.1 = a.1 := Fin.val_castSucc a
          have h3 : a.1 < j := a.2
          rw [h2]
          exact h3
        rw [dif_pos hc, h1]
  by_cases hm : m (j - 1) = true
  · rw [if_pos hm]
    have h := key (Eset m j n (p - 1)) (by
      intro θ
      rw [mem_Eset (show 0 < j by omega)]
      exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 hm⟩⟩)
    unfold E
    exact h
  · rw [if_neg hm]
    have h := key (placeSet m j n (p - 1)) (by
      intro θ
      constructor
      · intro hθ
        exact ⟨hθ, fun h1 => absurd h1 hm⟩
      · intro h
        exact h.1)
    unfold A
    exact h

/-- Joint closed form for `A` and `E`, by induction on `p` then `j`. -/
lemma A_E_eq_choose (m : ℕ → Bool) : ∀ p n j, p ≤ n →
    (A m j n p = if j ≤ p then
        (p - j + blocksBefore m j).choose (blocksBefore m j) else 0) ∧
    (E m j n p = if (1 ≤ j ∧ j ≤ p) then
        (p - j + blocksBefore m j - 1).choose (blocksBefore m j - 1) else 0) := by
  intro p
  induction p with
  | zero =>
    intro n j hpn
    constructor
    · by_cases hj : j = 0
      · subst hj
        simp [A_zero, blocksBefore_zero]
      · rw [if_neg (show ¬ j ≤ 0 by omega)]
        have h : placeSet m j n 0 = ∅ :=
          placeSet_eq_empty_of_lt (show 0 < j from by omega)
        simp [A, h]
    · by_cases hj : j = 0
      · subst hj
        simp [E_zero]
      · rw [if_neg (show ¬ (1 ≤ j ∧ j ≤ 0) by omega)]
        have h : Eset m j n 0 = ∅ := by
          have hsub : Eset m j n 0 ⊆ placeSet m j n 0 := Finset.filter_subset _ _
          rw [placeSet_eq_empty_of_lt (show 0 < j from by omega)] at hsub
          exact Finset.subset_empty.mp hsub
        simp [E, h]
  | succ p ihp =>
    intro n j hpn
    have hpn' : p ≤ n := le_trans (Nat.le_succ p) hpn
    have hihp := ihp n j hpn'
    obtain ⟨ihA_p, ihE_p⟩ := hihp
    -- step over j for E at p + 1, using A at p (all j) which follows by
    -- the same induction structure: we prove E first by induction on j,
    -- invoking ihA_p at smaller j.
    have hA_all : ∀ jj : ℕ, A m jj n p =
        if jj ≤ p then (p - jj + blocksBefore m jj).choose (blocksBefore m jj) else 0 := by
      intro jj
      exact (ihp n jj hpn').1
    have hE_all : ∀ jj : ℕ, E m jj n p =
        if (1 ≤ jj ∧ jj ≤ p) then
          (p - jj + blocksBefore m jj - 1).choose (blocksBefore m jj - 1) else 0 := by
      intro jj
      exact (ihp n jj hpn').2
    have hE_succ : ∀ jj : ℕ, 1 ≤ jj →
        E m jj n (p + 1) =
          if jj ≤ p + 1 then
            (p + 1 - jj + blocksBefore m jj - 1).choose (blocksBefore m jj - 1) else 0 := by
      intro jj
      induction jj with
      | zero => intro h1; omega
      | succ jj ihjj =>
        intro _
        by_cases hjj : jj = 0
        · subst hjj
          rw [if_pos (show (0 + 1 : ℕ) ≤ p + 1 by omega)]
          have h := E_one m (n := n) (p := p + 1) (by omega) hpn
          rw [h]
          have h2 : blocksBefore m 1 =
              1 + ((Finset.range 0).filter fun i => m i = false).card := by
            unfold blocksBefore
            rw [if_neg (show (1 : ℕ) ≠ 0 by omega)]
          rw [h2]
          simp
        · have hjj1 : 1 ≤ jj := by omega
          have hb := blocksBefore_succ m (j := jj) hjj1
          have hkey := E_succ m hjj1 (show 1 ≤ p + 1 by omega) hpn
          have hpp : p + 1 - 1 = p := by omega
          rw [hpp] at hkey
          rw [hkey]
          by_cases hm : m (jj - 1) = true
          · rw [if_pos hm]
            have hfalse : ¬ (m (jj - 1) = false) := by
              intro hf
              rw [hm] at hf
              simp at hf
            have hb2 : blocksBefore m (jj + 1) = blocksBefore m jj := by
              rw [hb, if_neg hfalse, add_zero]
            by_cases hcase : jj + 1 ≤ p + 1
            · rw [if_pos hcase]
              by_cases hcase2 : jj ≤ p
              · rw [hE_all jj, if_pos (show 1 ≤ jj ∧ jj ≤ p from ⟨hjj1, hcase2⟩)]
                have harg : p - jj + blocksBefore m jj - 1 =
                    p + 1 - (jj + 1) + blocksBefore m (jj + 1) - 1 := by omega
                rw [harg, hb2]
              · exfalso
                omega
            · rw [if_neg hcase, hE_all jj, if_neg (show ¬ (1 ≤ jj ∧ jj ≤ p) by omega)]
          · rw [if_neg hm, hA_all jj]
            have hmfalse : m (jj - 1) = false := by
              cases h : m (jj - 1) <;> simp_all
            have hb2 : blocksBefore m (jj + 1) = blocksBefore m jj + 1 := by
              rw [hb, if_pos hmfalse]
            by_cases hcase : jj + 1 ≤ p + 1
            · rw [if_pos hcase]
              by_cases hcase2 : jj ≤ p
              · rw [if_pos hcase2]
                have harg1 : p - jj + blocksBefore m jj =
                    p + 1 - (jj + 1) + blocksBefore m (jj + 1) - 1 := by omega
                have harg2 : blocksBefore m jj = blocksBefore m (jj + 1) - 1 := by omega
                rw [harg1, harg2]
              · exfalso
                omega
            · rw [if_neg hcase, if_neg (show ¬ jj ≤ p by omega)]
    constructor
    · -- A at p + 1
      have hsplit := A_eq_A_pred_add_E m j n (p + 1)
      have hpp : p + 1 - 1 = p := by omega
      rw [hpp] at hsplit
      rw [hsplit, ihA_p]
      by_cases hj : j = 0
      · subst hj
        simp [A_zero, E_zero, blocksBefore_zero]
      · have hj0 : 0 < j := by omega
        have hb1 : 1 ≤ blocksBefore m j := blocksBefore_pos hj0
        set b := blocksBefore m j with hbdef
        by_cases hcase : j ≤ p + 1
        · rw [if_pos hcase]
          by_cases hcase2 : j ≤ p
          · rw [if_pos hcase2, hE_succ j hj0, if_pos hcase]
            have hpos : 0 < b := hb1
            obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
            have e1 : b - 1 = b' := by omega
            rw [show p + 1 - j + blocksBefore m j - 1 = p - j + b from by omega,
              show blocksBefore m j - 1 = b' from by omega, hb']
            have hpascal : (((p - j + (b' + 1)) + 1).choose (b' + 1)) =
                (p - j + (b' + 1)).choose b' + (p - j + (b' + 1)).choose (b' + 1) :=
              Nat.choose_succ_succ' _ _
            have h3 : p + 1 - j + (b' + 1) = (p - j + (b' + 1)) + 1 := by omega
            rw [h3, hpascal, Nat.add_comm]
          · have hjeq : j = p + 1 := by omega
            subst hjeq
            have hset : placeSet m (p + 1) n p = ∅ :=
              placeSet_eq_empty_of_lt (by omega : p < p + 1)
            have hA0 : A m (p + 1) n p = 0 := by simp [A, hset]
            rw [if_neg (show ¬ p + 1 ≤ p by omega), hE_succ (p + 1) (by omega),
              if_pos (show p + 1 ≤ p + 1 by omega)]
            have hb1' : 1 ≤ b := hb1
            obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
            have earg : p + 1 - (p + 1) + blocksBefore m (p + 1) - 1 = b' := by
              have h2 : blocksBefore m (p + 1) = b := hbdef.symm
              omega
            have earg2 : blocksBefore m (p + 1) - 1 = b' := by
              have h2 : blocksBefore m (p + 1) = b := hbdef.symm
              omega
            have earg3 : p + 1 - (p + 1) + b = b' + 1 := by omega
            rw [earg, earg2, earg3, hb', Nat.choose_self]
            simp
        · rw [if_neg hcase, hE_succ j hj0,
            if_neg hcase,
            if_neg (show ¬ j ≤ p by omega), add_zero]
    · -- E at p + 1
      by_cases hj : j = 0
      · subst hj
        simp [E_zero]
      · have hj0 : 0 < j := by omega
        rw [hE_succ j hj0]
        by_cases hcase : j ≤ p + 1
        · rw [if_pos hcase, if_pos (show 1 ≤ j ∧ j ≤ p + 1 from ⟨hj0, hcase⟩)]
        · rw [if_neg hcase, if_neg (show ¬ (1 ≤ j ∧ j ≤ p + 1) from fun h => hcase h.2)]

/-- Blocks after dropping the first letter: `blocksAfter m j` counts blocks
among letters `1..j` of `m`. -/
def blocksAfter (m : ℕ → Bool) (j : ℕ) : ℕ :=
  blocksBefore (fun i => m (i + 1)) j

/-- Closed form for `A`. -/
lemma A_eq_choose (m : ℕ → Bool) (j n p : ℕ) (hpn : p ≤ n) :
    A m j n p = if j ≤ p then (p - j + blocksBefore m j).choose (blocksBefore m j) else 0 :=
  (A_E_eq_choose m p n j hpn).1

/-- Closed form for `E`. -/
lemma E_eq_choose (m : ℕ → Bool) (j n p : ℕ) (hpn : p ≤ n) :
    E m j n p =
      if (1 ≤ j ∧ j ≤ p) then
        (p - j + blocksBefore m j - 1).choose (blocksBefore m j - 1) else 0 :=
  (A_E_eq_choose m p n j hpn).2

/-! ### Classification by use of the last four positions -/

/-- `idx` uses the position `n - 4 + t` (compare `UsesTail`,
which is the same condition when `4 ≤ n`). -/
def usesTail {n k : ℕ} (idx : Fin k → Fin n) (t : ℕ) : Prop :=
  ∃ a : Fin k, (idx a).1 = n - 4 + t

/-- Placements using exactly the tail positions in `S` (for `t < 4`). -/
noncomputable def classSet (m : ℕ → Bool) (k n : ℕ) (S : Finset ℕ) :
    Finset (Fin k → Fin n) := by
  classical
  exact Finset.univ.filter fun idx =>
    StrictMono idx ∧ Resp m idx ∧ ∀ t, t < 4 → (usesTail idx t ↔ t ∈ S)

lemma mem_classSet (S : Finset ℕ) {idx : Fin k → Fin n} :
    idx ∈ classSet m k n S ↔
      StrictMono idx ∧ Resp m idx ∧ ∀ t, t < 4 → (usesTail idx t ↔ t ∈ S) := by
  rw [classSet]
  simp

lemma card_fin_Ico (k c d : ℕ) (hcd : c ≤ d) (hdk : d ≤ k) :
    (Finset.univ.filter fun a : Fin k => c ≤ a.1 ∧ a.1 < d).card = d - c := by
  have key : (Finset.univ.filter fun a : Fin k => c ≤ a.1 ∧ a.1 < d).card =
      (Finset.univ : Finset (Fin (d - c))).card := by
    apply Finset.card_bij (fun a ha => (⟨a.1 - c, by
      have h2 := (Finset.mem_filter.mp ha).2
      omega⟩ : Fin (d - c)))
    · intro a _
      exact Finset.mem_univ _
    · intro a1 ha1 a2 ha2 h
      have e : a1.1 - c = a2.1 - c := congrArg Fin.val h
      have e1 : c ≤ a1.1 ∧ a1.1 < d := (Finset.mem_filter.mp ha1).2
      have e2 : c ≤ a2.1 ∧ a2.1 < d := (Finset.mem_filter.mp ha2).2
      exact Fin.ext (by omega)
    · intro b _
      have hb : b.1 < d - c := b.2
      have hdk2 : d ≤ k := hdk
      have hcd : c ≤ d := hcd
      refine ⟨⟨c + b.1, by omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right c b.1,
          by show c + b.1 < d; omega⟩
      · exact Fin.ext (by show c + b.1 - c = b.1; omega)
  rw [key, Finset.card_univ, Fintype.card_fin]

lemma card_fin_ge (k c : ℕ) (hck : c ≤ k) :
    (Finset.univ.filter fun a : Fin k => c ≤ a.1).card = k - c := by
  have h : (Finset.univ.filter fun a : Fin k => c ≤ a.1) =
      Finset.univ.filter fun a : Fin k => c ≤ a.1 ∧ a.1 < k := by
    apply Finset.filter_congr
    intro a _
    exact ⟨fun h1 => ⟨h1, a.2⟩, fun h1 => h1.1⟩
  rw [h, card_fin_Ico k c k hck le_rfl]

lemma card_fin_lt (k d : ℕ) (hdk : d ≤ k) :
    (Finset.univ.filter fun a : Fin k => a.1 < d).card = d := by
  have h : (Finset.univ.filter fun a : Fin k => a.1 < d) =
      Finset.univ.filter fun a : Fin k => 0 ≤ a.1 ∧ a.1 < d := by
    apply Finset.filter_congr
    intro a _
    exact ⟨fun h1 => ⟨Nat.zero_le _, h1⟩, fun h1 => h1.2⟩
  rw [h, card_fin_Ico k 0 d (Nat.zero_le d) hdk, Nat.sub_zero]

/-- An element of a finset of naturals is determined by how many elements
lie below it. -/
lemma eq_of_card_filter_lt_eq {U : Finset ℕ} {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U)
    (h : (U.filter (· < u)).card = (U.filter (· < v)).card) : u = v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exfalso
    have hsub : U.filter (· < u) ⊆ U.filter (· < v) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hlt⟩
    have hss : U.filter (· < u) ⊂ U.filter (· < v) := by
      refine ⟨hsub, fun hsub2 => ?_⟩
      have hu2 : u ∈ U.filter (· < v) := Finset.mem_filter.mpr ⟨hu, hlt⟩
      have h3 := hsub2 hu2
      rw [Finset.mem_filter] at h3
      exact lt_irrefl u h3.2
    have h4 := Finset.card_lt_card hss
    omega
  · exact heq
  · exfalso
    have hsub : U.filter (· < v) ⊆ U.filter (· < u) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hgt⟩
    have hss : U.filter (· < v) ⊂ U.filter (· < u) := by
      refine ⟨hsub, fun hsub2 => ?_⟩
      have hv2 : v ∈ U.filter (· < u) := Finset.mem_filter.mpr ⟨hv, hgt⟩
      have h3 := hsub2 hv2
      rw [Finset.mem_filter] at h3
      exact lt_irrefl v h3.2
    have h4 := Finset.card_lt_card hss
    omega

/-- `tailVal` is the increasing enumeration of `S` (`Finset.orderEmbOfFin`). -/
noncomputable def tailVal (S : Finset ℕ) (b : Fin S.card) : ℕ :=
  S.orderEmbOfFin rfl b

lemma tailVal_mem (S : Finset ℕ) (b : Fin S.card) : tailVal S b ∈ S :=
  Finset.orderEmbOfFin_mem S rfl b

lemma tailVal_strictMono (S : Finset ℕ) : StrictMono (tailVal S) :=
  (S.orderEmbOfFin rfl).strictMono

lemma tailVal_lt {n : ℕ} (hn : 4 ≤ n) (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    (b : Fin S.card) : tailVal S b < 4 :=
  hS4 _ (tailVal_mem S b)

lemma tailVal_surj (S : Finset ℕ) {t : ℕ} (htS : t ∈ S) :
    ∃ b : Fin S.card, tailVal S b = t := by
  have h := Finset.range_orderEmbOfFin S rfl
  have : t ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [h]
    exact htS
  obtain ⟨b, hb⟩ := this
  exact ⟨b, hb⟩

lemma card_S_eq_card {n r : ℕ} (hn : 4 ≤ n) (S : Finset ℕ) (tv : Fin r → Fin n)
    (htv : StrictMono tv) (htvge : ∀ b : Fin r, n - 4 ≤ (tv b).1)
    (hS : ∀ t : ℕ, t < 4 → ((∃ b : Fin r, (tv b).1 = n - 4 + t) ↔ t ∈ S))
    (hS4 : ∀ t ∈ S, t < 4) : S.card = r := by
  classical
  set U : Finset ℕ := S.image (fun t => n - 4 + t) with hU
  have hinj : Function.Injective (fun t : ℕ => n - 4 + t) := by
    intro a b hab
    have h2 : n - 4 + a = n - 4 + b := hab
    omega
  have hUcard : U.card = S.card := Finset.card_image_of_injective S hinj
  have hUimg : U = Finset.univ.image (fun b : Fin r => (tv b).1) := by
    ext u
    simp only [hU, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, htS, rfl⟩
      obtain ⟨b, hb⟩ := (hS t (hS4 t htS)).mpr htS
      exact ⟨b, hb⟩
    · rintro ⟨b, rfl⟩
      have hge := htvge b
      have hb1 : (tv b).1 < n := (tv b).2
      exact ⟨(tv b).1 - (n - 4), (hS _ (by omega)).mp ⟨b, by omega⟩,
        by show n - 4 + ((tv b).1 - (n - 4)) = (tv b).1; omega⟩
  have hinj2 : Function.Injective (fun b : Fin r => (tv b).1) :=
    Fin.val_injective.comp htv.injective
  rw [hUimg, Finset.card_image_of_injective _ hinj2, Finset.card_univ,
    Fintype.card_fin] at hUcard
  exact hUcard.symm

/-- For a strictly monotone tuple the indices with value below the bound
`P = n - 4` form an initial segment. -/
lemma filter_val_lt_eq_initial {n k : ℕ} (P : ℕ) (idx : Fin k → Fin n)
    (hmono : StrictMono idx) :
    Finset.univ.filter (fun a : Fin k => (idx a).1 < P) =
      Finset.univ.filter (fun a : Fin k => a.1 <
        (Finset.univ.filter fun a : Fin k => (idx a).1 < P).card) := by
  classical
  set j := (Finset.univ.filter fun a : Fin k => (idx a).1 < P).card with hj
  set L : Finset (Fin k) := Finset.univ.filter (fun a => (idx a).1 < P) with hL
  have hjeq : j = L.card := by rw [hj, hL]
  apply le_antisymm
  · -- L ⊆ initial segment of length j: every element of L lies below j, since
    -- the elements of L are ≤ its own index count.
    intro a ha
    rw [hL, Finset.mem_filter] at ha
    obtain ⟨_, hlt⟩ := ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    push_neg at hge
    have hsub : Finset.univ.filter (fun b : Fin k => b.1 ≤ a.1) ⊆ L := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨_, hx2⟩ := hx
      show x ∈ Finset.univ.filter (fun a : Fin k => (idx a).1 < P)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases he : x = a
      · subst he; exact hlt
      · have hltx : idx x < idx a := hmono (by
          show x < a
          have h1 : x.1 ≤ a.1 := hx2
          have h2 : x ≠ a := he
          have h3 : x.1 ≠ a.1 := fun h => h2 (Fin.ext h)
          omega)
        have hltx1 : (idx x).1 < (idx a).1 := hltx
        omega
    have hcardle := Finset.card_le_card hsub
    have hcardI : (Finset.univ.filter fun b : Fin k => b.1 ≤ a.1).card = a.1 + 1 := by
      have hrewrite : (Finset.univ.filter fun b : Fin k => b.1 ≤ a.1) =
          Finset.univ.filter (fun b : Fin k => b.1 < a.1 + 1) := by
        apply Finset.filter_congr
        intro b _
        exact ⟨fun h1 => by omega, fun h1 => by omega⟩
      rw [hrewrite, card_fin_lt k (a.1 + 1) (by have := a.2; omega)]
    rw [hcardI, ← hjeq] at hcardle
    omega
  · -- initial segment ⊆ L: if some b < j had idx b ≥ P, then all indices ≤ b
    -- are outside L, giving card L < j, contradiction. More directly: every
    -- index < j is in L because |L| = j and L ⊆ {< j} with both finite of
    -- equal card.
    have hsub1 : L ⊆ Finset.univ.filter (fun b : Fin k => b.1 < j) := by
      intro a ha
      rw [hL, Finset.mem_filter] at ha
      obtain ⟨_, hlt⟩ := ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      push_neg at hge
      have hsub : Finset.univ.filter (fun b : Fin k => b.1 ≤ a.1) ⊆ L := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨_, hx2⟩ := hx
        show x ∈ Finset.univ.filter (fun a : Fin k => (idx a).1 < P)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases he : x = a
        · subst he; exact hlt
        · have hltx : idx x < idx a := hmono (by
            show x < a
            have h1 : x.1 ≤ a.1 := hx2
            have h2 : x ≠ a := he
            have h3 : x.1 ≠ a.1 := fun h => h2 (Fin.ext h)
            omega)
          have hltx1 : (idx x).1 < (idx a).1 := hltx
          omega
      have hcardle := Finset.card_le_card hsub
      have hcardI : (Finset.univ.filter fun b : Fin k => b.1 ≤ a.1).card = a.1 + 1 := by
        have hrewrite : (Finset.univ.filter fun b : Fin k => b.1 ≤ a.1) =
            Finset.univ.filter (fun b : Fin k => b.1 < a.1 + 1) := by
          apply Finset.filter_congr
          intro b _
          exact ⟨fun h1 => by omega, fun h1 => by omega⟩
        rw [hrewrite, card_fin_lt k (a.1 + 1) (by have := a.2; omega)]
      rw [hcardI, ← hjeq] at hcardle
      omega
    have hcardle := Finset.card_le_card hsub1
    have hjk : j ≤ k := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun a : Fin k => (idx a).1 < P) Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [card_fin_lt k j hjk, ← hjeq] at hcardle
    have hEq : L = Finset.univ.filter (fun b : Fin k => b.1 < j) := by
      apply Finset.eq_of_subset_of_card_le hsub1
      rw [card_fin_lt k j hjk, ← hjeq]
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨_, haj⟩ := ha
    have hmem : a ∈ Finset.univ.filter (fun b : Fin k => b.1 < j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩
    rw [← hEq] at hmem
    exact hmem

/-- First `j` indices are below the bound. -/
lemma head_lt_of_card_filter {n k j P : ℕ} (idx : Fin k → Fin n) (hmono : StrictMono idx)
    (hj : (Finset.univ.filter fun a : Fin k => (idx a).1 < P).card = j)
    {a : Fin k} (ha : a.1 < j) : (idx a).1 < P := by
  have h := filter_val_lt_eq_initial P idx hmono
  rw [hj] at h
  have hmem : a ∈ Finset.univ.filter (fun a : Fin k => (idx a).1 < P) := by
    rw [h, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ha⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Indices at or after `j` are at least the bound. -/
lemma tail_ge_of_card_filter {n k j P : ℕ} (idx : Fin k → Fin n) (hmono : StrictMono idx)
    (hj : (Finset.univ.filter fun a : Fin k => (idx a).1 < P).card = j)
    {a : Fin k} (ha : j ≤ a.1) : P ≤ (idx a).1 := by
  by_contra hlt
  push_neg at hlt
  have hmem : a ∈ Finset.univ.filter (fun a : Fin k => (idx a).1 < P) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  have h := filter_val_lt_eq_initial P idx hmono
  rw [hj] at h
  rw [h, Finset.mem_filter] at hmem
  omega

lemma card_filter_class_eq {n k : ℕ} (hn : 4 ≤ n) (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    (idx : Fin k → Fin n) (hmono : StrictMono idx)
    (huse : ∀ t, t < 4 → (usesTail idx t ↔ t ∈ S)) :
    (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card + S.card = k := by
  classical
  set j := (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card with hj
  have hjk : j ≤ k := by
    have hle := Finset.card_le_card (Finset.filter_subset
      (fun a : Fin k => (idx a).1 < n - 4) Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have htk : k - j = S.card := by
    have hmono' : StrictMono (idx ∘ fun b : Fin (k - j) => (⟨j + b.1, by have hb := b.2; omega⟩ : Fin k)) := by
      intro a b hab
      exact hmono (show (⟨j + a.1, by have ha := a.2; omega⟩ : Fin k) <
        (⟨j + b.1, by have hb := b.2; omega⟩ : Fin k) from Nat.add_lt_add_left hab j)
    have hge' : ∀ b : Fin (k - j), n - 4 ≤
        ↑((idx ∘ fun b : Fin (k - j) => (⟨j + b.1, by have hb := b.2; omega⟩ : Fin k)) b) := by
      intro b
      exact tail_ge_of_card_filter idx hmono hj (by
        show j ≤ (⟨j + b.1, by have hb := b.2; omega⟩ : Fin k).1
        simp only [hj]
        omega)
    have hS' : ∀ t : ℕ, t < 4 →
        ((∃ b : Fin (k - j), ↑((idx ∘ fun b : Fin (k - j) =>
          (⟨j + b.1, by have hb := b.2; omega⟩ : Fin k)) b) = n - 4 + t) ↔ t ∈ S) := by
      intro t ht
      constructor
      · rintro ⟨b, hb⟩
        exact (huse t ht).mp (by
          refine ⟨⟨j + b.1, by have hb2 := b.2; omega⟩, ?_⟩
          exact hb)
      · intro htS
        obtain ⟨a, ha⟩ := (huse t ht).mpr htS
        have hge2 : j ≤ a.1 := by
          by_contra hlt2
          push_neg at hlt2
          have hlt3 := head_lt_of_card_filter idx hmono hj (a := a) hlt2
          omega
        refine ⟨⟨a.1 - j, by
          have h2 := a.2
          omega⟩, ?_⟩
        show (idx ⟨j + (a.1 - j), by
          have h2 := a.2
          omega⟩).1 = n - 4 + t
        have heq : (⟨j + (a.1 - j), by have h2 := a.2; omega⟩ : Fin k) = a :=
          Fin.ext (by show j + (a.1 - j) = a.1; omega)
        rw [heq]
        exact ha
    have h := card_S_eq_card hn S (idx ∘ fun b : Fin (k - j) => (⟨j + b.1, by have hb := b.2; omega⟩ : Fin k))
      hmono' hge' hS' hS4
    omega
  omega

/-- Embedding of the head indices `Fin j` into `Fin k` (needs `j ≤ k`). -/
def embHead (j k : ℕ) (hjk : j ≤ k) : Fin j → Fin k :=
  fun a => ⟨a.1, by have ha := a.2; omega⟩

/-- Embedding of the tail indices `Fin (k - j)` into `Fin k`. -/
def embTail (j k : ℕ) : Fin (k - j) → Fin k :=
  fun b => ⟨j + b.1, by have hb := b.2; omega⟩

lemma embHead_val (j k : ℕ) (hjk : j ≤ k) (a : Fin j) : (embHead j k hjk a).1 = a.1 := rfl

lemma embTail_val (j k : ℕ) (b : Fin (k - j)) : (embTail j k b).1 = j + b.1 := rfl

lemma embHead_strictMono (j k : ℕ) (hjk : j ≤ k) : StrictMono (embHead j k hjk) := by
  intro a b hab
  exact hab

lemma embTail_strictMono (j k : ℕ) : StrictMono (embTail j k) := by
  intro a b hab
  show j + a.1 < j + b.1
  omega

/-- Head of a class placement is a placement into `< n - 4`. -/
lemma head_mem_placeSet {n k j : ℕ} (idx : Fin k → Fin n) (hmono : StrictMono idx)
    (hresp : Resp m idx)
    (hj : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = j) :
    (fun a : Fin j => idx (embHead j k (by
      have hle := Finset.card_le_card (Finset.filter_subset
        (fun a : Fin k => (idx a).1 < n - 4) Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega) a)) ∈ placeSet m j n (n - 4) := by
  rw [mem_placeSet]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    exact hmono (embHead_strictMono j k _ hab)
  · intro i hi
    have hi1 : m i.1 = true := hi
    have hjk : j ≤ k := by
      have hle := Finset.card_le_card (Finset.filter_subset
        (fun a : Fin k => (idx a).1 < n - 4) Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    have h := hresp ⟨i.1, by have hi2 := i.2; omega⟩ hi1
    show (idx (embHead j k hjk ⟨i.1 + 1, by have hi2 := i.2; omega⟩)).1 =
      (idx (embHead j k hjk ⟨i.1, by have hi2 := i.2; omega⟩)).1 + 1
    have e1 : embHead j k hjk ⟨i.1 + 1, by have hi2 := i.2; omega⟩ =
        (⟨i.1 + 1, by have hi2 := i.2; omega⟩ : Fin k) := Fin.ext rfl
    have e2 : embHead j k hjk ⟨i.1, by have hi2 := i.2; omega⟩ =
        (⟨i.1, by have hi2 := i.2; omega⟩ : Fin k) := Fin.ext rfl
    rw [e1, e2]
    exact h
  · intro a
    have hjk : j ≤ k := by
      have hle := Finset.card_le_card (Finset.filter_subset
        (fun a : Fin k => (idx a).1 < n - 4) Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    exact head_lt_of_card_filter idx hmono hj (a := embHead j k hjk a) (by
      show a.1 < j
      exact a.2)

/-- Tail of a class placement hits exactly `S` (as values `n - 4 + t`). -/
lemma tail_uses {n k j : ℕ} (idx : Fin k → Fin n) (hmono : StrictMono idx)
    (hj : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = j)
    (S : Finset ℕ) (huse : ∀ t, t < 4 → (usesTail idx t ↔ t ∈ S)) :
    ∀ t, t < 4 → ((∃ b : Fin (k - j), (idx (embTail j k b)).1 = (n - 4) + t) ↔ t ∈ S) := by
  intro t ht
  constructor
  · rintro ⟨b, hb⟩
    exact (huse t ht).mp ⟨embTail j k b, hb⟩
  · intro htS
    obtain ⟨a, ha⟩ := (huse t ht).mpr htS
    have hge : ¬ a.1 < j := by
      intro hlt
      have h2 := head_lt_of_card_filter idx hmono hj hlt
      omega
    have hk : j ≤ k := by
      have hle := Finset.card_le_card (Finset.filter_subset
        (fun a : Fin k => (idx a).1 < n - 4) Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    refine ⟨⟨a.1 - j, by have h2 := a.2; omega⟩, ?_⟩
    have heq : embTail j k ⟨a.1 - j, by have h2 := a.2; omega⟩ = a :=
      Fin.ext (by show j + (a.1 - j) = a.1; omega)
    rw [heq]
    exact ha

/-- The tail of a class placement is `n - 4 + tailVal`. -/
lemma tail_eq_tailVal {n k j : ℕ} (hn : 4 ≤ n) (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    (hj : j + S.card = k) (idx : Fin k → Fin n) (hmono : StrictMono idx)
    (hjcard : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = j)
    (huse : ∀ t, t < 4 → (usesTail idx t ↔ t ∈ S)) :
    ∀ b : Fin S.card, (idx (embTail j k (Fin.cast (by omega) b))).1 =
      (n - 4) + tailVal S b := by
  intro b
  classical
  have hcard : k - j = S.card := by omega
  set f : Fin S.card → ℕ := fun b => (idx (embTail j k (Fin.cast hcard.symm b))).1 - (n - 4) with hf
  have hfmono : StrictMono f := by
    intro a b hab
    have h1 : idx (embTail j k (Fin.cast hcard.symm a)) <
        idx (embTail j k (Fin.cast hcard.symm b)) :=
      hmono (embTail_strictMono j k (by
        show (Fin.cast hcard.symm a) < (Fin.cast hcard.symm b)
        exact hab))
    have h1v : (idx (embTail j k (Fin.cast hcard.symm a))).1 <
        (idx (embTail j k (Fin.cast hcard.symm b))).1 := h1
    have hge1 : n - 4 ≤ (idx (embTail j k (Fin.cast hcard.symm a))).1 :=
      tail_ge_of_card_filter idx hmono hjcard (by
        show j ≤ (embTail j k (Fin.cast hcard.symm a)).1
        show j ≤ j + a.1
        omega)
    have hge2 : n - 4 ≤ (idx (embTail j k (Fin.cast hcard.symm b))).1 :=
      tail_ge_of_card_filter idx hmono hjcard (by
        show j ≤ (embTail j k (Fin.cast hcard.symm b)).1
        show j ≤ j + b.1
        omega)
    show (idx (embTail j k (Fin.cast hcard.symm a))).1 - (n - 4) <
      (idx (embTail j k (Fin.cast hcard.symm b))).1 - (n - 4)
    omega
  have hfmem : ∀ b : Fin S.card, f b ∈ S := by
    intro b
    have hge : n - 4 ≤ (idx (embTail j k (Fin.cast hcard.symm b))).1 :=
      tail_ge_of_card_filter idx hmono hjcard (by
        show j ≤ (embTail j k (Fin.cast hcard.symm b)).1
        show j ≤ j + b.1
        omega)
    have hlt4 : (idx (embTail j k (Fin.cast hcard.symm b))).1 - (n - 4) < 4 := by
      have h1 := (idx (embTail j k (Fin.cast hcard.symm b))).2
      omega
    exact (huse _ hlt4).mp ⟨embTail j k (Fin.cast hcard.symm b), by
      show (idx (embTail j k (Fin.cast hcard.symm b))).1 =
        n - 4 + ((idx (embTail j k (Fin.cast hcard.symm b))).1 - (n - 4))
      omega⟩
  have hfeq : ∀ b : Fin S.card, f b = tailVal S b := by
    have huniq : f = S.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hfmem hfmono
    intro b
    have h2 : f b = S.orderEmbOfFin rfl b := by rw [huniq]
    exact h2
  have hge : n - 4 ≤ (idx (embTail j k (Fin.cast hcard.symm b))).1 :=
    tail_ge_of_card_filter idx hmono hjcard (by
      show j ≤ (embTail j k (Fin.cast hcard.symm b)).1
      show j ≤ j + b.1
      omega)
  have h1 := hfeq b
  show (idx (embTail j k (Fin.cast hcard.symm b))).1 = n - 4 + tailVal S b
  have h2 : (idx (embTail j k (Fin.cast hcard.symm b))).1 - (n - 4) = tailVal S b := h1
  omega

/-- Values below the bound are exactly the first `j`. -/
lemma values_lt_iff {n k j : ℕ} (idx : Fin k → Fin n) (hmono : StrictMono idx)
    (hj : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = j) :
    ∀ a : Fin k, (idx a).1 < n - 4 ↔ a.1 < j := by
  intro a
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    have h2 := tail_ge_of_card_filter idx hmono hj hge
    omega
  · intro hlt
    exact head_lt_of_card_filter idx hmono hj hlt

/-- Concatenation of a head placement with the tail positions of `S`:
`glue θ` has first `j` entries `θ` and remaining entries given by
`tailVal`, the increasing enumeration of `S`. -/
noncomputable def glue {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n)
    (hS4 : ∀ t ∈ S, t < 4) (θ : Fin j → Fin n) :
    Fin (j + S.card) → Fin n :=
  fun a => if h : a.1 < j then θ ⟨a.1, h⟩ else ⟨n - 4 + tailVal S ⟨a.1 - j, by
    have h1 : a.1 < j + S.card := a.2
    omega⟩, by
    have h1 : a.1 < j + S.card := a.2
    have h2 : tailVal S ⟨a.1 - j, by omega⟩ < 4 := tailVal_lt hn S hS4 _
    omega⟩

lemma tail_ge_of_glue {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n) :
    ∀ b : Fin S.card, n - 4 ≤ (glue S hn hS4 θ (Fin.natAdd j b)).1 := by
  intro b
  unfold glue
  rw [dif_neg (by
    show ¬ (j + b.1) < j
    omega)]
  show n - 4 ≤ n - 4 + tailVal S ⟨j + b.1 - j, by
    have hb := b.2
    omega⟩
  omega

lemma tail_val_glue {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n) :
    ∀ b : Fin S.card, (glue S hn hS4 θ (Fin.natAdd j b)).1 =
      (n - 4) + tailVal S ⟨b.1, by have hb := b.2; omega⟩ := by
  intro b
  have hb : b.1 < S.card := b.2
  have hlt : (Fin.natAdd j b).1 - j < S.card := by
    show j + b.1 - j < S.card
    omega
  have he : (⟨(Fin.natAdd j b).1 - j, hlt⟩ : Fin S.card) = ⟨b.1, hb⟩ :=
    Fin.ext (by
      show (Fin.natAdd j b).1 - j = b.1
      show j + b.1 - j = b.1
      omega)
  unfold glue
  rw [dif_neg (by
    show ¬ (j + b.1) < j
    omega)]
  simp only [he]

lemma glue_head {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n) (a : Fin j) :
    (glue S hn hS4 θ (Fin.castAdd S.card a)) = θ a := by
  have hlt : (Fin.castAdd S.card a).1 < j := by
    show a.1 < j
    exact a.2
  have he : (⟨(Fin.castAdd S.card a).1, hlt⟩ : Fin j) = a :=
    Fin.ext (Fin.val_castAdd a _)
  unfold glue
  rw [dif_pos hlt, he]

lemma glue_head_val {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n) (a : Fin j) :
    ((fun x => glue S hn hS4 θ (Fin.castAdd S.card x)) a).1 = (θ a).1 := by
  show (glue S hn hS4 θ (Fin.castAdd S.card a)).1 = (θ a).1
  rw [glue_head]

lemma glue_tail_card_filter {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n) (hθ : ∀ a : Fin j, (θ a).1 < n - 4) :
    (Finset.univ.filter fun a : Fin (j + S.card) => (glue S hn hS4 θ a).1 < n - 4).card = j := by
  classical
  have hEq : Finset.univ.filter (fun a : Fin (j + S.card) => (glue S hn hS4 θ a).1 < n - 4) =
      Finset.univ.filter (fun a : Fin (j + S.card) => a.1 < j) := by
    apply Finset.filter_congr
    intro a _
    by_cases ha : a.1 < j
    · have h1 : (glue S hn hS4 θ a).1 = (θ ⟨a.1, ha⟩).1 := by
        unfold glue
        rw [dif_pos ha]
      constructor
      · intro _
        exact ha
      · intro _
        rw [h1]
        exact hθ _
    · have hnot : ¬ a.1 < j := ha
      have hge : n - 4 ≤ (glue S hn hS4 θ a).1 := by
        unfold glue
        rw [dif_neg hnot]
        show n - 4 ≤ n - 4 + tailVal S ⟨a.1 - j, by
          have h2 := a.2
          omega⟩
        omega
      constructor
      · intro h
        omega
      · intro h
        omega
  rw [hEq, card_fin_lt (j + S.card) j (Nat.le_add_right j S.card)]

lemma glue_StrictMono {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n)
    (hθmono : StrictMono θ) (hθlt : ∀ a : Fin j, (θ a).1 < n - 4) :
    StrictMono (glue S hn hS4 θ) := by
  intro a b hab
  have hab1 : a.1 < b.1 := hab
  by_cases hb : b.1 < j
  · have ha : a.1 < j := by omega
    show (glue S hn hS4 θ a) < (glue S hn hS4 θ b)
    have e1 : (glue S hn hS4 θ a) = θ ⟨a.1, ha⟩ := by
      unfold glue
      rw [dif_pos ha]
    have e2 : (glue S hn hS4 θ b) = θ ⟨b.1, hb⟩ := by
      unfold glue
      rw [dif_pos hb]
    rw [e1, e2]
    exact hθmono (show (⟨a.1, ha⟩ : Fin j) < ⟨b.1, hb⟩ from hab1)
  · have hbge : j ≤ b.1 := by omega
    by_cases ha2 : a.1 < j
    · show (glue S hn hS4 θ a) < (glue S hn hS4 θ b)
      have e1 : (glue S hn hS4 θ a) = θ ⟨a.1, ha2⟩ := by
        unfold glue
        rw [dif_pos ha2]
      have e2 : (glue S hn hS4 θ b).1 = (n - 4) + tailVal S ⟨b.1 - j, by
        have h2 := b.2
        omega⟩ := by
        unfold glue
        rw [dif_neg hb]
      rw [e1]
      show (θ ⟨a.1, ha2⟩).1 < (glue S hn hS4 θ b).1
      rw [e2]
      have hlt := hθlt ⟨a.1, ha2⟩
      omega
    · have hage : j ≤ a.1 := by omega
      show (glue S hn hS4 θ a) < (glue S hn hS4 θ b)
      have e1 : (glue S hn hS4 θ a).1 = (n - 4) + tailVal S ⟨a.1 - j, by
        have h2 := a.2
        omega⟩ := by
        unfold glue
        rw [dif_neg ha2]
      have e2 : (glue S hn hS4 θ b).1 = (n - 4) + tailVal S ⟨b.1 - j, by
        have h2 := b.2
        omega⟩ := by
        unfold glue
        rw [dif_neg hb]
      have e1' : (⟨a.1 - j, by have h2 := a.2; omega⟩ : Fin S.card) <
          (⟨b.1 - j, by have h2 := b.2; omega⟩ : Fin S.card) := by
        show a.1 - j < b.1 - j
        omega
      have hstrict := tailVal_strictMono S e1'
      show (glue S hn hS4 θ a).1 < (glue S hn hS4 θ b).1
      rw [e1, e2]
      omega

lemma glue_usesTail_iff {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n)
    (hθlt : ∀ a : Fin j, (θ a).1 < n - 4) :
    ∀ t, t < 4 → (usesTail (glue S hn hS4 θ) t ↔ t ∈ S) := by
  intro t ht
  constructor
  · rintro ⟨a, ha⟩
    by_cases ha2 : a.1 < j
    · have e1 : (glue S hn hS4 θ a) = θ ⟨a.1, ha2⟩ := by
        unfold glue
        rw [dif_pos ha2]
      have hlt := hθlt ⟨a.1, ha2⟩
      omega
    · have hage : j ≤ a.1 := by omega
      have e1 : (glue S hn hS4 θ a).1 = (n - 4) + tailVal S ⟨a.1 - j, by
        have h2 := a.2
        omega⟩ := by
        unfold glue
        rw [dif_neg ha2]
      rw [e1] at ha
      have htvlt : tailVal S ⟨a.1 - j, by have h2 := a.2; omega⟩ < 4 :=
        tailVal_lt hn S hS4 _
      have heq : tailVal S ⟨a.1 - j, by have h2 := a.2; omega⟩ = t := by omega
      have hmem : tailVal S ⟨a.1 - j, by have h2 := a.2; omega⟩ ∈ S :=
        tailVal_mem S _
      rw [heq] at hmem
      exact hmem
  · intro htS
    obtain ⟨b, hb⟩ := tailVal_surj S htS
    refine ⟨Fin.natAdd j b, ?_⟩
    rw [tail_val_glue S hn hS4 θ b]
    have h1 : (⟨b.1, by have hb2 := b.2; omega⟩ : Fin S.card) = b := Fin.ext rfl
    rw [h1, hb]

lemma glue_head_val_eq {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n) {a : Fin (j + S.card)} (ha : a.1 < j) :
    (glue S hn hS4 θ a).1 = (θ ⟨a.1, ha⟩).1 := by
  unfold glue
  rw [dif_pos ha]

lemma glue_tail_val_eq {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n) {a : Fin (j + S.card)} (ha : ¬ a.1 < j) :
    (glue S hn hS4 θ a).1 = (n - 4) + tailVal S ⟨a.1 - j, by
      have h2 := a.2
      omega⟩ := by
  unfold glue
  rw [dif_neg ha]

/-- `Resp` for a glued tuple. The boundary gap (`i = j - 1`, need `j > 0`)
is discharged by `hboundary`; interior tail gaps (`i ≥ j`) by `htailadj`.
Both are hypotheses: for the six classes they are either vacuous or
checked directly from the mask bits. -/
lemma glue_Resp {n j : ℕ} (S : Finset ℕ) (hn : 4 ≤ n) (hS4 : ∀ t ∈ S, t < 4)
    (θ : Fin j → Fin n) (hθresp : Resp m θ) (hθlt : ∀ a, (θ a).1 < n - 4)
    (hboundary : ∀ (hj0 : 0 < j), m (j - 1) = true →
      (θ ⟨j - 1, by omega⟩).1 = n - 5 ∧
      ∀ b : Fin S.card, (Fin.natAdd j b).1 = j → tailVal S b = 0)
    (htailadj : ∀ b : Fin (S.card - 1), m (j + b.1) = true →
      tailVal S ⟨b.1 + 1, by have hb := b.2; omega⟩ = tailVal S ⟨b.1, by have hb := b.2; omega⟩ + 1) :
    Resp m (glue S hn hS4 θ) := by
  intro i hi
  have hi1 : m i.1 = true := hi
  by_cases hhead : i.1 + 1 < j
  · have h := hθresp ⟨i.1, by omega⟩ hi1
    have e1 : (glue S hn hS4 θ) ⟨i.1 + 1, by have hi2 := i.2; omega⟩ =
        θ ⟨i.1 + 1, hhead⟩ := by
      unfold glue
      rw [dif_pos hhead]
    have e2 : (glue S hn hS4 θ) ⟨i.1, by have hi2 := i.2; omega⟩ =
        θ ⟨i.1, by omega⟩ := by
      unfold glue
      have hlt : (⟨i.1, by have hi2 := i.2; omega⟩ : Fin (j + S.card)).1 < j := by
        show i.1 < j
        omega
      rw [dif_pos hlt]
    rw [e1, e2]
    exact h
  · -- i.1 + 1 ≥ j, i.e. i.1 ≥ j - 1. Two cases: boundary (i.1 = j-1) or tail.
    push_neg at hhead
    by_cases hbound : i.1 + 1 = j
    · have hj0 : 0 < j := by omega
      have hmj : m (j - 1) = true := by
        have he : j - 1 = i.1 := by omega
        rw [he]
        exact hi1
      obtain ⟨hlast, htv0⟩ := hboundary hj0 hmj
      have e2 : (glue S hn hS4 θ) ⟨i.1, by have hi2 := i.2; omega⟩ =
          θ ⟨i.1, by omega⟩ := by
        unfold glue
        have hlt : (⟨i.1, by have hi2 := i.2; omega⟩ : Fin (j + S.card)).1 < j := by
          show i.1 < j
          have h2 : i.1 + 1 = j := hbound
          omega
        rw [dif_pos hlt]
      have e1val : ((glue S hn hS4 θ) ⟨i.1 + 1, by have hi2 := i.2; omega⟩).1 =
          (n - 4) + tailVal S ⟨i.1 + 1 - j, by have h2 := i.2; omega⟩ := by
        unfold glue
        rw [dif_neg (by
          show ¬ (i.1 + 1 : ℕ) < j
          omega)]
      rw [e2, e1val]
      show (n - 4) + tailVal S ⟨i.1 + 1 - j, by have h2 := i.2; omega⟩ =
        (θ ⟨i.1, by omega⟩).1 + 1
      have hlt : i.1 + 1 - j < S.card := by
        have h2 := i.2
        have h3 : i.1 + 1 = j := hbound
        omega
      have hidx0 : (Fin.natAdd j ⟨i.1 + 1 - j, hlt⟩).1 = j := by
        have h2 : i.1 + 1 = j := hbound
        have h3 : 0 < j := hj0
        show j + (i.1 + 1 - j) = j
        omega
      have htv0' : tailVal S ⟨i.1 + 1 - j, by have h2 := i.2; omega⟩ = 0 :=
        htv0 _ hidx0
      rw [htv0']
      have heqlast : (⟨i.1, by omega⟩ : Fin j) = ⟨j - 1, by omega⟩ :=
        Fin.ext (by show i.1 = j - 1; omega)
      have hcontra : (θ ⟨j - 1, by omega⟩).1 < n - 4 := hθlt _
      rw [hlast] at hcontra
      rw [heqlast, hlast]
      show n - 4 + 0 = n - 5 + 1
      omega
    · -- tail gap: i.1 ≥ j, both entries in the tail.
      have hjle : j ≤ i.1 := by
        have h2 : i.1 + 1 ≠ j := hbound
        omega
      have e2val : ((glue S hn hS4 θ) ⟨i.1, by have hi2 := i.2; omega⟩).1 =
          (n - 4) + tailVal S ⟨i.1 - j, by have h2 := i.2; omega⟩ := by
        unfold glue
        rw [dif_neg (by
          show ¬ (i.1 : ℕ) < j
          omega)]
      have e1val : ((glue S hn hS4 θ) ⟨i.1 + 1, by have hi2 := i.2; omega⟩).1 =
          (n - 4) + tailVal S ⟨i.1 + 1 - j, by have h2 := i.2; omega⟩ := by
        unfold glue
        rw [dif_neg (by
          show ¬ (i.1 + 1 : ℕ) < j
          omega)]
      rw [e2val, e1val]
      show (n - 4) + tailVal S ⟨i.1 + 1 - j, by have h2 := i.2; omega⟩ =
        (n - 4) + tailVal S ⟨i.1 - j, by have h2 := i.2; omega⟩ + 1
      have hsucc : tailVal S ⟨i.1 + 1 - j, by have h2 := i.2; omega⟩ =
          tailVal S ⟨i.1 - j, by have h2 := i.2; omega⟩ + 1 := by
        have hlt : i.1 - j < S.card - 1 := by
          have h2 : i.1 < j + S.card - 1 := i.2
          omega
        have hlt' : i.1 - j < S.card := by omega
        have h := htailadj ⟨i.1 - j, hlt⟩ (by
          show m (j + (i.1 - j)) = true
          have he : j + (i.1 - j) = i.1 := by omega
          rw [he]
          exact hi1)
        have he1 : (⟨i.1 - j + 1, by have h2 := i.2; omega⟩ : Fin S.card) =
            ⟨i.1 + 1 - j, by have h2 := i.2; omega⟩ := Fin.ext (by
          show i.1 - j + 1 = i.1 + 1 - j
          omega)
        have he2 : (⟨i.1 - j, hlt'⟩ : Fin S.card) =
            ⟨i.1 - j, by have h2 := i.2; omega⟩ := Fin.ext rfl
        have h' : tailVal S ⟨i.1 - j + 1, by have h2 := i.2; omega⟩ =
            tailVal S ⟨i.1 - j, hlt'⟩ + 1 := by
          have h2 : tailVal S ⟨i.1 - j + 1, by have h3 := i.2; omega⟩ =
              tailVal S ⟨(⟨i.1 - j, hlt⟩ : Fin (S.card - 1)).1, by
                have h4 := (⟨i.1 - j, hlt⟩ : Fin (S.card - 1)).2
                omega⟩ + 1 := h
          have he2' : (⟨(⟨i.1 - j, hlt⟩ : Fin (S.card - 1)).1, by
              have h4 := (⟨i.1 - j, hlt⟩ : Fin (S.card - 1)).2
              omega⟩ : Fin S.card) = ⟨i.1 - j, hlt'⟩ := Fin.ext rfl
          rw [he2'] at h2
          exact h2
        rw [he1, he2] at h'
        exact h'
      rw [hsucc]
      omega

/-- Bijection between class placements and head placements. -/
lemma classSet_card_bij_placeSet {n : ℕ} (hn : 4 ≤ n) (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    {j : ℕ} (hj : j + S.card = k)
    (hboundary : ∀ θ ∈ placeSet m j n (n - 4), ∀ (hj0 : 0 < j), m (j - 1) = true →
      (θ ⟨j - 1, by omega⟩).1 = n - 5 ∧
      ∀ b : Fin S.card, (Fin.natAdd j b).1 = j → tailVal S b = 0)
    (htailadj : ∀ b : Fin (S.card - 1), m (j + b.1) = true →
      tailVal S ⟨b.1 + 1, by have hb := b.2; omega⟩ = tailVal S ⟨b.1, by have hb := b.2; omega⟩ + 1) :
    (classSet m k n S).card = (placeSet m j n (n - 4)).card := by
  classical
  have hjk : j ≤ k := by omega
  apply Finset.card_bij (fun idx _ => fun a : Fin j => idx (embHead j k hjk a))
  · intro idx hidx
    rw [mem_classSet] at hidx
    obtain ⟨hmono, hresp, huse⟩ := hidx
    have hjcard : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = j := by
      have h := card_filter_class_eq hn S hS4 idx hmono huse
      omega
    exact head_mem_placeSet idx hmono hresp hjcard
  · intro idx1 h1 idx2 h2 hhead
    rw [mem_classSet] at h1 h2
    obtain ⟨hmono1, hresp1, huse1⟩ := h1
    obtain ⟨hmono2, hresp2, huse2⟩ := h2
    have hjcard1 : (Finset.univ.filter fun a : Fin k => (idx1 a).1 < n - 4).card = j := by
      have h := card_filter_class_eq hn S hS4 idx1 hmono1 huse1
      omega
    have hjcard2 : (Finset.univ.filter fun a : Fin k => (idx2 a).1 < n - 4).card = j := by
      have h := card_filter_class_eq hn S hS4 idx2 hmono2 huse2
      omega
    funext a
    by_cases ha : a.1 < j
    · have h1a := congrFun hhead ⟨a.1, ha⟩
      have he : embHead j k hjk ⟨a.1, ha⟩ = a := Fin.ext rfl
      rw [he] at h1a
      exact h1a
    · -- tail: both tails equal the tailVal enumeration
      have hcard : k - j = S.card := by omega
      have ha' : a.1 < k := a.2
      have hge : j ≤ a.1 := by omega
      have hbS : a.1 - j < S.card := by omega
      have h1eq := tail_eq_tailVal hn S hS4 hj idx1 hmono1 hjcard1 huse1 ⟨a.1 - j, hbS⟩
      have h2eq := tail_eq_tailVal hn S hS4 hj idx2 hmono2 hjcard2 huse2 ⟨a.1 - j, hbS⟩
      have he1 : embTail j k (Fin.cast hcard.symm ⟨a.1 - j, hbS⟩) = a :=
        Fin.ext (by show j + (a.1 - j) = a.1; omega)
      rw [he1] at h1eq h2eq
      exact Fin.ext (by rw [h1eq, h2eq])
  · intro θ hθ
    rw [mem_placeSet] at hθ
    obtain ⟨hθmono, hθresp, hθlt⟩ := hθ
    have hjk : j + S.card = k := hj
    refine ⟨fun a => glue S hn hS4 θ (Fin.cast hjk.symm a), ?_, ?_⟩
    · rw [mem_classSet]
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab
        have hab1 : a.1 < b.1 := hab
        have h := glue_StrictMono S hn hS4 θ hθmono hθlt
        have hlt : (Fin.cast hjk.symm a) < (Fin.cast hjk.symm b) := by
          show (Fin.cast hjk.symm a).1 < (Fin.cast hjk.symm b).1
          exact hab1
        exact h hlt
      · intro i hi
        have hresp_glue : Resp m (glue S hn hS4 θ) := by
          apply glue_Resp S hn hS4 θ hθresp hθlt
          · intro hj0 hmj
            exact hboundary θ (by
              rw [mem_placeSet]
              exact ⟨hθmono, hθresp, hθlt⟩) hj0 hmj
          · exact htailadj
        have h := hresp_glue ⟨i.1, by
          have hi2 := i.2
          have hcast : (Fin.cast hjk.symm ⟨i.1, by omega⟩ : Fin (j + S.card)).1 = i.1 := rfl
          omega⟩ hi
        show ((fun a => glue S hn hS4 θ (Fin.cast hjk.symm a))
          ⟨i.1 + 1, by have hi2 := i.2; omega⟩).1 =
          ((fun a => glue S hn hS4 θ (Fin.cast hjk.symm a))
          ⟨i.1, by have hi2 := i.2; omega⟩).1 + 1
        have ecast1 : (Fin.cast hjk.symm (⟨i.1 + 1, by have hi2 := i.2; omega⟩ : Fin k)) =
            (⟨i.1 + 1, by have hi2 := i.2; omega⟩ : Fin (j + S.card)) := Fin.ext rfl
        have ecast2 : (Fin.cast hjk.symm (⟨i.1, by have hi2 := i.2; omega⟩ : Fin k)) =
            (⟨i.1, by have hi2 := i.2; omega⟩ : Fin (j + S.card)) := Fin.ext rfl
        show (glue S hn hS4 θ (Fin.cast hjk.symm ⟨i.1 + 1, by have hi2 := i.2; omega⟩)).1 =
          (glue S hn hS4 θ (Fin.cast hjk.symm ⟨i.1, by have hi2 := i.2; omega⟩)).1 + 1
        rw [ecast1, ecast2]
        exact h
      · intro t ht
        have h := glue_usesTail_iff S hn hS4 θ hθlt t ht
        constructor
        · rintro ⟨a, ha⟩
          exact h.mp ⟨Fin.cast hjk.symm a, by
            show (glue S hn hS4 θ (Fin.cast hjk.symm a)).1 = n - 4 + t
            exact ha⟩
        · intro htS
          obtain ⟨b, hb⟩ := h.mpr htS
          refine ⟨Fin.cast hjk b, ?_⟩
          show (glue S hn hS4 θ (Fin.cast hjk.symm (Fin.cast hjk b))).1 = n - 4 + t
          have ecast : Fin.cast hjk.symm (Fin.cast hjk b) = b := by
            rw [Fin.cast_cast]
            simp
          rw [ecast]
          exact hb
    · funext a
      show glue S hn hS4 θ (Fin.cast hjk.symm (embHead j k (by omega) a)) = θ a
      have e : Fin.cast hjk.symm (embHead j k (by omega) a) = Fin.castAdd S.card a :=
        Fin.ext (by show a.1 = a.1; rfl)
      rw [e, glue_head S hn hS4 θ a]

/-- If every head placement ends at `n - 5`, then placeSet = Eset. -/
lemma placeSet_eq_Eset_of_last_eq {n j : ℕ} (hj0 : 0 < j)
    (h : ∀ θ ∈ placeSet m j n (n - 4), (θ ⟨j - 1, by omega⟩).1 = n - 5) :
    (placeSet m j n (n - 4)).card = E m j n (n - 4) := by
  have hEq : placeSet m j n (n - 4) = Eset m j n (n - 4) := by
    ext θ
    rw [mem_Eset hj0]
    constructor
    · intro hθ
      exact ⟨hθ, h θ hθ⟩
    · intro hθ
      exact hθ.1
  rw [hEq]
  rfl

/-- Head ends forced by a true boundary mask bit combined with `θ` being a
head of some class element: used only through `classSet_card_eq_of_boundary`. -/
lemma tailVal_zero_of_mem_zero {S : Finset ℕ} (h0 : (0 : ℕ) ∈ S) :
    ∀ b : Fin S.card, b.1 = 0 → tailVal S b = 0 := by
  intro b hb
  obtain ⟨c, hc⟩ := tailVal_surj S h0
  have hc0 : c.1 = 0 := by
    by_contra hne
    push Not at hne
    have hlt : tailVal S ⟨0, by have hb2 := b.2; omega⟩ < tailVal S c :=
      tailVal_strictMono S (show (⟨0, by have hb2 := b.2; omega⟩ : Fin S.card) < c by
        show 0 < c.1
        omega)
    omega
  have hceq : c = b := Fin.ext (by omega)
  rw [hceq] at hc
  exact hc

lemma head_last_eq_of_mem_class {n k j : ℕ} (hn : 4 ≤ n) (S : Finset ℕ)
    (hS4 : ∀ t ∈ S, t < 4) (hj : j + S.card = k) (hcard : 0 < S.card) (h0S : (0 : ℕ) ∈ S)
    (idx : Fin k → Fin n) (hidx : idx ∈ classSet m k n S)
    (hj0 : 0 < j) (hmj : m (j - 1) = true) :
    ((fun a : Fin j => idx ⟨a.1, by have ha := a.2; omega⟩) ⟨j - 1, by omega⟩).1 = n - 5 := by
  rw [mem_classSet] at hidx
  obtain ⟨hmono, hresp, huse⟩ := hidx
  have hjcard : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = j := by
    have h := card_filter_class_eq hn S hS4 idx hmono huse
    omega
  have h := hresp ⟨j - 1, by
    have h2 : j + S.card = k := hj
    omega⟩ hmj
  have hval : (idx ⟨j - 1 + 1, by omega⟩).1 = (idx ⟨j - 1, by omega⟩).1 + 1 := h
  have h' : (idx ⟨j, by omega⟩).1 = (idx ⟨j - 1, by omega⟩).1 + 1 := by
    have e : (⟨j, by omega⟩ : Fin k) = ⟨j - 1 + 1, by omega⟩ :=
      Fin.ext (by show j = j - 1 + 1; omega)
    rw [e]
    exact hval
  have htail := tail_eq_tailVal hn S hS4 hj idx hmono hjcard huse
  have h0mem : ∀ b : Fin S.card, (Fin.natAdd j b).1 = j → tailVal S b = 0 := by
    intro b hb
    have hb0 : b.1 = 0 := by
      have h2 : (Fin.natAdd j b).1 = j + b.1 := Fin.val_natAdd j b
      omega
    exact tailVal_zero_of_mem_zero h0S b hb0
  have hfirst := htail ⟨0, hcard⟩
  have h0val : tailVal S ⟨0, hcard⟩ = 0 :=
    h0mem _ (by
      show (Fin.natAdd j ⟨0, hcard⟩ : Fin (j + S.card)).1 = j
      show j + 0 = j
      omega)
  have hnext_eq : (idx ⟨j, by omega⟩).1 = n - 4 := by
    have e : (⟨j, by omega⟩ : Fin k) =
        embTail j k (Fin.cast (by have h2 : j + S.card = k := hj; omega) ⟨0, hcard⟩) :=
      Fin.ext rfl
    rw [e, htail ⟨0, hcard⟩, h0val]
    omega
  have hlast_eq : ((fun a : Fin j => idx ⟨a.1, by have ha := a.2; omega⟩) ⟨j - 1, by omega⟩).1 =
      (idx ⟨j - 1, by omega⟩).1 := rfl
  rw [hlast_eq]
  omega

/-- Generic `A` count: the boundary gap `m (j-1)` is false, so every head
placement glues; requires the tail adjacency hypothesis `htailadj`. -/
lemma class_card_eq_A {n : ℕ} (hn : 4 ≤ n) (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    {j : ℕ} (hj : j + S.card = k) (hmj : m (j - 1) = false)
    (htailadj : ∀ b : Fin (S.card - 1), m (j + b.1) = true →
      tailVal S ⟨b.1 + 1, by have hb := b.2; omega⟩ =
        tailVal S ⟨b.1, by have hb := b.2; omega⟩ + 1) :
    (classSet m k n S).card = A m j n (n - 4) := by
  have h := classSet_card_bij_placeSet hn S hS4 hj (by
    intro θ hθ hj0 hmj'
    exfalso
    rw [hmj] at hmj'
    simp at hmj') htailadj
  rw [h]
  rfl

/-- Generic `E` count: the boundary gap `m (j-1)` is true. Every head of a
class element ends at `n - 5` (by `head_last_eq_of_mem_class`), and every
`Eset` head glues (boundary discharged by the ending condition). -/
lemma class_card_eq_E {n : ℕ} (hn : 4 ≤ n) (S : Finset ℕ) (hS4 : ∀ t ∈ S, t < 4)
    {j : ℕ} (hj : j + S.card = k) (hcard : 0 < S.card) (h0S : (0 : ℕ) ∈ S)
    (hj0 : 0 < j) (hmj : m (j - 1) = true)
    (htailadj : ∀ b : Fin (S.card - 1), m (j + b.1) = true →
      tailVal S ⟨b.1 + 1, by have hb := b.2; omega⟩ =
        tailVal S ⟨b.1, by have hb := b.2; omega⟩ + 1)
    (htv0 : ∀ b : Fin S.card, (Fin.natAdd j b).1 = j → tailVal S b = 0) :
    (classSet m k n S).card = E m j n (n - 4) := by
  classical
  -- Direct Eset bijection: classSet → Eset via head, Eset → classSet via glue.
  -- (hbij above maps to placeSet; replace by the Eset version.)
  have hbijE : (classSet m k n S).card = (Eset m j n (n - 4)).card := by
    apply Finset.card_bij (fun idx _ => fun a : Fin j =>
      idx ⟨a.1, by have ha := a.2; omega⟩)
    · intro idx hidx
      have hmem := hidx
      rw [mem_classSet] at hmem
      obtain ⟨hmono, hresp, huse⟩ := hmem
      have hjcard : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = j := by
        have h := card_filter_class_eq hn S hS4 idx hmono huse
        omega
      rw [mem_Eset hj0]
      have hhead : (fun a : Fin j => idx ⟨a.1, by have ha := a.2; omega⟩) ∈
          placeSet m j n (n - 4) := by
        have hjk : j ≤ k := by omega
        have he : (fun a : Fin j => idx ⟨a.1, by have ha := a.2; omega⟩) =
            fun a : Fin j => idx (embHead j k hjk a) := rfl
        rw [he]
        exact head_mem_placeSet idx hmono hresp hjcard
      refine ⟨hhead, ?_⟩
      exact head_last_eq_of_mem_class hn S hS4 hj hcard h0S idx hidx hj0 hmj
    · intro idx1 h1 idx2 h2 hhead
      rw [mem_classSet] at h1 h2
      obtain ⟨hmono1, hresp1, huse1⟩ := h1
      obtain ⟨hmono2, hresp2, huse2⟩ := h2
      have hjcard1 : (Finset.univ.filter fun a : Fin k => (idx1 a).1 < n - 4).card = j := by
        have h := card_filter_class_eq hn S hS4 idx1 hmono1 huse1
        omega
      have hjcard2 : (Finset.univ.filter fun a : Fin k => (idx2 a).1 < n - 4).card = j := by
        have h := card_filter_class_eq hn S hS4 idx2 hmono2 huse2
        omega
      funext a
      by_cases ha : a.1 < j
      · have h1a := congrFun hhead ⟨a.1, ha⟩
        exact h1a
      · have hcard : k - j = S.card := by omega
        have hbS : a.1 - j < S.card := by have h2 := a.2; omega
        have h1eq := tail_eq_tailVal hn S hS4 hj idx1 hmono1 hjcard1 huse1 ⟨a.1 - j, hbS⟩
        have h2eq := tail_eq_tailVal hn S hS4 hj idx2 hmono2 hjcard2 huse2 ⟨a.1 - j, hbS⟩
        have he1 : embTail j k (Fin.cast hcard.symm ⟨a.1 - j, hbS⟩) = a :=
          Fin.ext (by show j + (a.1 - j) = a.1; omega)
        rw [he1] at h1eq h2eq
        exact Fin.ext (by rw [h1eq, h2eq])
    · intro θ hθ
      rw [mem_Eset hj0] at hθ
      obtain ⟨hθplace, hθlast⟩ := hθ
      rw [mem_placeSet] at hθplace
      obtain ⟨hθmono, hθresp, hθlt⟩ := hθplace
      have hjk : j + S.card = k := hj
      refine ⟨fun a => glue S hn hS4 θ (Fin.cast hjk.symm a), ?_, ?_⟩
      · rw [mem_classSet]
        refine ⟨?_, ?_, ?_⟩
        · intro a b hab
          have hab1 : a.1 < b.1 := hab
          have h := glue_StrictMono S hn hS4 θ hθmono hθlt
          have hlt : (Fin.cast hjk.symm a) < (Fin.cast hjk.symm b) := by
            show (Fin.cast hjk.symm a).1 < (Fin.cast hjk.symm b).1
            exact hab1
          exact h hlt
        · intro i hi
          have hresp_glue : Resp m (glue S hn hS4 θ) := by
            apply glue_Resp S hn hS4 θ hθresp hθlt
            · intro hj0' hmj'
              exact ⟨hθlast, htv0⟩
            · exact htailadj
          have h := hresp_glue ⟨i.1, by
            have hi2 := i.2
            omega⟩ hi
          show (glue S hn hS4 θ (Fin.cast hjk.symm ⟨i.1 + 1, by have hi2 := i.2; omega⟩)).1 =
            (glue S hn hS4 θ (Fin.cast hjk.symm ⟨i.1, by have hi2 := i.2; omega⟩)).1 + 1
          have ecast1 : (Fin.cast hjk.symm (⟨i.1 + 1, by have hi2 := i.2; omega⟩ : Fin k)) =
              (⟨i.1 + 1, by have hi2 := i.2; omega⟩ : Fin (j + S.card)) := Fin.ext rfl
          have ecast2 : (Fin.cast hjk.symm (⟨i.1, by have hi2 := i.2; omega⟩ : Fin k)) =
              (⟨i.1, by have hi2 := i.2; omega⟩ : Fin (j + S.card)) := Fin.ext rfl
          rw [ecast1, ecast2]
          exact h
        · intro t ht
          have h := glue_usesTail_iff S hn hS4 θ hθlt t ht
          constructor
          · rintro ⟨a, ha⟩
            exact h.mp ⟨Fin.cast hjk.symm a, by
              show (glue S hn hS4 θ (Fin.cast hjk.symm a)).1 = n - 4 + t
              exact ha⟩
          · intro htS
            obtain ⟨b, hb⟩ := h.mpr htS
            refine ⟨Fin.cast hjk b, ?_⟩
            show (glue S hn hS4 θ (Fin.cast hjk.symm (Fin.cast hjk b))).1 = n - 4 + t
            have ecast : Fin.cast hjk.symm (Fin.cast hjk b) = b := by
              rw [Fin.cast_cast]
              simp
            rw [ecast]
            exact hb
      · funext a
        have hjk2 : j ≤ k := by omega
        show glue S hn hS4 θ (Fin.cast hjk.symm ⟨a.1, by have ha := a.2; omega⟩) = θ a
        have e : Fin.cast hjk.symm (⟨a.1, by have ha := a.2; omega⟩ : Fin k) =
            Fin.castAdd S.card a := Fin.ext (by show a.1 = a.1; rfl)
        rw [e, glue_head S hn hS4 θ a]
  rw [hbijE]
  rfl

lemma hS4_0123 : ∀ t ∈ ({0, 1, 2, 3} : Finset ℕ), t < 4 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  omega

lemma hS4_023 : ∀ t ∈ ({0, 2, 3} : Finset ℕ), t < 4 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  omega

lemma hS4_123 : ∀ t ∈ ({1, 2, 3} : Finset ℕ), t < 4 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  omega

lemma hS4_23 : ∀ t ∈ ({2, 3} : Finset ℕ), t < 4 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  omega

lemma hS4_012 : ∀ t ∈ ({0, 1, 2} : Finset ℕ), t < 4 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  omega

lemma hS4_12 : ∀ t ∈ ({1, 2} : Finset ℕ), t < 4 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  omega

/-- Six-class counts (the input of `tail_sum_formula`). -/
lemma class1111_card {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) :
    (classSet m k n {0, 1, 2, 3}).card =
      if 4 < k ∧ m (k - 5) = true then E m (k - 4) n (n - 4)
      else A m (k - 4) n (n - 4) := by
  classical
  set S : Finset ℕ := {0, 1, 2, 3} with hSdef
  have hScard : S.card = 4 := by decide
  have hj : (k - 4) + S.card = k := by omega
  have htv0 : ∀ b : Fin S.card, (Fin.natAdd (k - 4) b).1 = k - 4 → tailVal S b = 0 := by
    intro b hb
    have hb0 : b.1 = 0 := by
      have h2 : (Fin.natAdd (k - 4) b).1 = (k - 4) + b.1 := Fin.val_natAdd (k - 4) b
      omega
    have h0S : (0 : ℕ) ∈ S := by decide
    exact tailVal_zero_of_mem_zero h0S b hb0
  have htailadj : ∀ b : Fin (S.card - 1), m ((k - 4) + b.1) = true →
      tailVal S ⟨b.1 + 1, by have hb2 := b.2; omega⟩ =
        tailVal S ⟨b.1, by have hb2 := b.2; omega⟩ + 1 := by
    intro b _
    have hb2 : b.1 < 3 := by have := b.2; omega
    have hvals : ∀ u : Fin S.card, tailVal S u = u.1 := by
      intro u
      have hmem : u.1 ∈ S := by
        have h1 : u.1 < 4 := by have := u.2; omega
        simp only [hSdef, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hfilter_u : (S.filter (· < u.1)).card = u.1 := by
        have hEq : S.filter (· < u.1) = Finset.range u.1 := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hyS, hylt⟩
            exact hylt
          · intro hylt
            have hy4 : y < 4 := by have h2 := u.2; omega
            have hyS : y ∈ S := by
              simp only [hSdef, Finset.mem_insert, Finset.mem_singleton]
              omega
            exact ⟨hyS, hylt⟩
        rw [hEq, Finset.card_range]
      have hfilter_tv : (S.filter (· < tailVal S u)).card = u.1 := by
        have hEq : S.filter (· < tailVal S u) = Finset.univ.image (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hyS, hylt⟩
            obtain ⟨d, hd⟩ := tailVal_surj S hyS
            have hdlt : d < u := by
              by_contra hge
              push Not at hge
              have hle : tailVal S u ≤ tailVal S d := by
                by_cases he : u = d
                · subst he
                  exact le_refl _
                · have hlt : u < d := by
                    show u < d
                    have h1 : u.1 ≤ d.1 := hge
                    have h2 : u ≠ d := he
                    have h3 : u.1 ≠ d.1 := fun h => h2 (Fin.ext h)
                    omega
                  exact le_of_lt (tailVal_strictMono S hlt)
              omega
            have hd' : d.1 < u.1 := hdlt
            exact ⟨⟨d.1, hd'⟩, by
              show tailVal S ⟨d.1, by have h2 := d.2; omega⟩ = y
              have he : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) = d := Fin.ext rfl
              rw [he, hd]⟩
          · rintro ⟨d, rfl⟩
            have hdlt : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) < u := by
              show d.1 < u.1
              exact d.2
            exact ⟨tailVal_mem S _, tailVal_strictMono S hdlt⟩
        rw [hEq]
        have hinj : Function.Injective (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          intro a b hab
          have h1 : tailVal S ⟨a.1, by have ha := a.2; omega⟩ =
              tailVal S ⟨b.1, by have hb := b.2; omega⟩ := hab
          have h2 : (⟨a.1, by have ha := a.2; omega⟩ : Fin S.card) =
              ⟨b.1, by have hb := b.2; omega⟩ :=
            (tailVal_strictMono S).injective h1
          have h3 : a.1 = b.1 := by
            have h2v := congrArg Fin.val h2
            exact h2v
          exact Fin.ext h3
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have heq : tailVal S u = u.1 := by
        apply eq_of_card_filter_lt_eq (tailVal_mem S u) hmem
        rw [hfilter_tv, hfilter_u]
      exact heq
    rw [hvals ⟨b.1 + 1, by omega⟩, hvals ⟨b.1, by omega⟩]
  by_cases hm : 4 < k ∧ m (k - 5) = true
  · rw [if_pos hm]
    obtain ⟨hk5, hmtrue⟩ := hm
    have hmk : m ((k - 4) - 1) = true := by
      have h2 : (k - 4) - 1 = k - 5 := by omega
      rw [h2]
      exact hmtrue
    have hj0 : 0 < k - 4 := by omega
    exact class_card_eq_E hn S hS4_0123 hj (by omega) (by decide) hj0 hmk htailadj htv0
  · rw [if_neg hm]
    by_cases hk4 : k = 4
    · subst hk4
      have hbij := classSet_card_bij_placeSet hn S hS4_0123 hj (by
        intro θ hθ hj0' hmj'
        exact absurd hj0' (by simp)) htailadj
      rw [hbij]
      rfl
    · have hkgt : 4 < k := by omega
      have hmkfalse : m (k - 5) = false := by
        by_contra hne
        apply hm
        exact ⟨hkgt, by cases h : m (k - 5) <;> simp_all⟩
      have hmfalse : m ((k - 4) - 1) = false := by
        have h2 : (k - 4) - 1 = k - 5 := by omega
        rw [h2]
        exact hmkfalse
      exact class_card_eq_A hn S hS4_0123 hj hmfalse htailadj

lemma class_card_eq_empty_of_boundary {n : ℕ} (hn : 4 ≤ n) (S : Finset ℕ)
    (hS4 : ∀ t ∈ S, t < 4) {j : ℕ} (hj : j + S.card = k) (hcard : 0 < S.card) (hj0 : 0 < j)
    (hmj : m (j - 1) = true)
    (h0S : (0 : ℕ) ∉ S) :
    (classSet m k n S).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro idx hidx
  rw [mem_classSet] at hidx
  obtain ⟨hmono, hresp, huse⟩ := hidx
  have hjcard : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = j := by
    have h := card_filter_class_eq hn S hS4 idx hmono huse
    omega
  have h := hresp ⟨j - 1, by
    have h2 : j + S.card = k := hj
    omega⟩ hmj
  have hval : (idx ⟨j - 1 + 1, by omega⟩).1 = (idx ⟨j - 1, by omega⟩).1 + 1 := h
  have h' : (idx ⟨j, by omega⟩).1 = (idx ⟨j - 1, by omega⟩).1 + 1 := by
    have e : (⟨j, by omega⟩ : Fin k) = ⟨j - 1 + 1, by omega⟩ :=
      Fin.ext (by show j = j - 1 + 1; omega)
    rw [e]
    exact hval
  have hmem0 : (0 : ℕ) ∈ S := by
    have hfirst : (idx ⟨j, by omega⟩).1 = n - 4 := by
      have hjk2 : j < k := by omega
      have hge : n - 4 ≤ (idx ⟨j, by omega⟩).1 :=
        tail_ge_of_card_filter idx hmono hjcard (by
          show j ≤ j
          exact le_refl _)
      have hle : (idx ⟨j, by omega⟩).1 ≤ n - 4 := by
        have h2 : (idx ⟨j - 1, by omega⟩).1 + 1 = (idx ⟨j, by omega⟩).1 := h'.symm
        have h3 : (idx ⟨j - 1, by omega⟩).1 < n - 4 :=
          head_lt_of_card_filter idx hmono hjcard (a := ⟨j - 1, by omega⟩) (by
            show j - 1 < j
            omega)
        omega
      omega
    have hlt4 : (0 : ℕ) < 4 := by omega
    exact (huse 0 hlt4).mp ⟨⟨j, by omega⟩, by
      show (idx ⟨j, by omega⟩).1 = n - 4 + 0
      rw [hfirst]
      omega⟩
  exact h0S hmem0

/-- Six-class counts (continued). -/
lemma class1011_card {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) :
    (classSet m k n {0, 2, 3}).card =
      if m (k - 3) = true then 0
      else if m (k - 4) = true then E m (k - 3) n (n - 4) else A m (k - 3) n (n - 4) := by
  classical
  set S : Finset ℕ := {0, 2, 3} with hSdef
  have hScard : S.card = 3 := by decide
  have hj : (k - 3) + S.card = k := by omega
  have htv0 : ∀ b : Fin S.card, (Fin.natAdd (k - 3) b).1 = k - 3 → tailVal S b = 0 := by
    intro b hb
    have hb0 : b.1 = 0 := by
      have h2 : (Fin.natAdd (k - 3) b).1 = (k - 3) + b.1 := Fin.val_natAdd (k - 3) b
      omega
    have h0S : (0 : ℕ) ∈ S := by decide
    exact tailVal_zero_of_mem_zero h0S b hb0
  have hvals : ∀ u : Fin S.card, tailVal S u =
        (if u.1 = 0 then 0 else if u.1 = 1 then 2 else 3) := by
      intro u
      have hu4 : u.1 < 3 := by have := u.2; omega
      have hfilter_u : (S.filter (· < (if u.1 = 0 then 0 else if u.1 = 1 then 2 else 3))).card = u.1 := by
        have hEq : S.filter (· < (if u.1 = 0 then 0 else if u.1 = 1 then 2 else 3)) =
            (if u.1 = 0 then ∅ else if u.1 = 1 then {0} else {0, 2}) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty, iff_false]
          by_cases h0 : u.1 = 0
          · norm_num [h0, hSdef, Finset.mem_insert, Finset.mem_singleton] <;> omega
          · by_cases h1 : u.1 = 1
            · norm_num [h0, h1, hSdef, Finset.mem_insert, Finset.mem_singleton] <;>
                constructor <;> intro h <;> omega
            · have h2 : u.1 = 2 := by omega
              norm_num [h0, h1, h2, hSdef, Finset.mem_insert, Finset.mem_singleton] <;>
                constructor <;> intro h <;> omega
        rw [hEq]
        by_cases h0 : u.1 = 0
        · simp [h0]
        · by_cases h1 : u.1 = 1
          · simp [h0, h1]
          · have h2 : u.1 = 2 := by omega
            simp [h0, h1, h2]
      have hfilter_tv : (S.filter (· < tailVal S u)).card = u.1 := by
        have hEq : S.filter (· < tailVal S u) =
            Finset.univ.image (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hyS, hylt⟩
            obtain ⟨d, hd⟩ := tailVal_surj S hyS
            have hdlt : d < u := by
              by_contra hge
              push Not at hge
              have hle : tailVal S u ≤ tailVal S d := by
                by_cases he : u = d
                · subst he
                  exact le_refl _
                · have hlt : u < d := by
                    show u < d
                    have h1 : u.1 ≤ d.1 := hge
                    have h2 : u ≠ d := he
                    have h3 : u.1 ≠ d.1 := fun h => h2 (Fin.ext h)
                    omega
                  exact le_of_lt (tailVal_strictMono S hlt)
              omega
            have hd' : d.1 < u.1 := hdlt
            exact ⟨⟨d.1, hd'⟩, by
              show tailVal S ⟨d.1, by have h2 := d.2; omega⟩ = y
              have he : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) = d := Fin.ext rfl
              rw [he, hd]⟩
          · rintro ⟨d, rfl⟩
            have hdlt : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) < u := by
              show d.1 < u.1
              exact d.2
            exact ⟨tailVal_mem S _, tailVal_strictMono S hdlt⟩
        rw [hEq]
        have hinj : Function.Injective (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          intro a b hab
          have h1 : tailVal S ⟨a.1, by have ha := a.2; omega⟩ =
              tailVal S ⟨b.1, by have hb := b.2; omega⟩ := hab
          have h2 : (⟨a.1, by have ha := a.2; omega⟩ : Fin S.card) =
              ⟨b.1, by have hb := b.2; omega⟩ :=
            (tailVal_strictMono S).injective h1
          have h3 : a.1 = b.1 := by
            have h2v := congrArg Fin.val h2
            exact h2v
          exact Fin.ext h3
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hmem : (if u.1 = 0 then 0 else if u.1 = 1 then 2 else 3) ∈ S := by
        by_cases h0 : u.1 = 0
        · simp [h0]
          decide
        · by_cases h1 : u.1 = 1
          · simp [h0, h1]
            decide
          · have h2 : u.1 = 2 := by omega
            simp [h0, h1, h2]
            decide
      have heq : tailVal S u = (if u.1 = 0 then 0 else if u.1 = 1 then 2 else 3) := by
        apply eq_of_card_filter_lt_eq (tailVal_mem S u) hmem
        rw [hfilter_tv, hfilter_u]
      exact heq
  have htailadj : ∀ (hx : m (k - 3) = false) (b : Fin (S.card - 1)),
      m ((k - 3) + b.1) = true →
      tailVal S ⟨b.1 + 1, by have hb2 := b.2; omega⟩ =
        tailVal S ⟨b.1, by have hb2 := b.2; omega⟩ + 1 := by
    intro hx b hmb
    have hb2 : b.1 < 2 := by have := b.2; omega
    have h1 := hvals ⟨b.1 + 1, by omega⟩
    have h2 := hvals ⟨b.1, by omega⟩
    rw [h1, h2]
    by_cases hb0 : b.1 = 0
    · exfalso
      have e : (k - 3) + b.1 = k - 3 := by rw [hb0]; simp
      rw [e, hx] at hmb
      simp at hmb
    · have hb1 : b.1 = 1 := by omega
      norm_num [hb0, hb1]
  by_cases hx : m (k - 3) = true
  · rw [if_pos hx]
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro idx hidx
    rw [mem_classSet] at hidx
    obtain ⟨hmono, hresp, huse⟩ := hidx
    have hjcard : (Finset.univ.filter fun a : Fin k => (idx a).1 < n - 4).card = k - 3 := by
      have h := card_filter_class_eq hn S hS4_023 idx hmono huse
      omega
    have htail := tail_eq_tailVal hn S hS4_023 hj idx hmono hjcard huse
    have h := hresp ⟨k - 3, by omega⟩ hx
    have h' : (idx ⟨k - 2, by omega⟩).1 = (idx ⟨k - 3, by omega⟩).1 + 1 := by
      have hval : (idx (⟨k - 3 + 1, by
          have h2 : (k - 3) + S.card = k := hj
          omega⟩ : Fin k)).1 = (idx ⟨k - 3, by omega⟩).1 + 1 := h
      have e : (⟨k - 2, by omega⟩ : Fin k) = ⟨k - 3 + 1, by
          have h2 : (k - 3) + S.card = k := hj
          omega⟩ :=
        Fin.ext (by show k - 2 = k - 3 + 1; omega)
      rw [e]
      exact hval
    have htv0 : tailVal S ⟨0, by omega⟩ = 0 :=
      tailVal_zero_of_mem_zero (by decide) _ rfl
    have htv1 : tailVal S ⟨1, by omega⟩ = 2 := by
      have h2 := hvals ⟨1, by omega⟩
      norm_num at h2
      exact h2
    have hjeq : S.card = k - (k - 3) := by omega
    have h0lt : (0 : ℕ) < S.card := by omega
    have h1lt : (1 : ℕ) < S.card := by omega
    have hfirst' : (idx ⟨k - 3, by omega⟩).1 = n - 4 := by
      have e : (⟨k - 3, by omega⟩ : Fin k) =
          embTail (k - 3) k (Fin.cast hjeq ⟨0, h0lt⟩) :=
        Fin.ext rfl
      rw [e, htail ⟨0, h0lt⟩, htv0]
      omega
    have hsecond' : (idx ⟨k - 2, by omega⟩).1 = n - 4 + 2 := by
      have e : (⟨k - 2, by omega⟩ : Fin k) =
          embTail (k - 3) k (Fin.cast hjeq ⟨1, h1lt⟩) :=
        Fin.ext (by show k - 2 = k - 3 + (1 : ℕ); omega)
      rw [e, htail ⟨1, h1lt⟩, htv1]
    omega
  · rw [if_neg hx]
    by_cases hw : m (k - 4) = true
    · rw [if_pos hw]
      have hmk : m ((k - 3) - 1) = true := by
        have h2 : (k - 3) - 1 = k - 4 := by omega
        rw [h2]
        exact hw
      have hj0 : 0 < k - 3 := by omega
      have hxfalse : m (k - 3) = false := by
        cases h : m (k - 3) <;> simp_all
      exact class_card_eq_E hn S hS4_023 hj (by omega) (by decide) hj0 hmk (htailadj hxfalse) htv0
    · rw [if_neg hw]
      have hmfalse : m ((k - 3) - 1) = false := by
        have h2 : (k - 3) - 1 = k - 4 := by omega
        rw [h2]
        cases h : m (k - 4) <;> simp_all
      have hxfalse : m (k - 3) = false := by
        cases h : m (k - 3) <;> simp_all
      exact class_card_eq_A hn S hS4_023 hj hmfalse (htailadj hxfalse)

lemma class0111_card {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) :
    (classSet m k n {1, 2, 3}).card =
      if m (k - 4) = true then 0 else A m (k - 3) n (n - 4) := by
  classical
  set S : Finset ℕ := {1, 2, 3} with hSdef
  have hScard : S.card = 3 := by decide
  have hj : (k - 3) + S.card = k := by omega
  by_cases hw : m (k - 4) = true
  · rw [if_pos hw]
    have hmk : m ((k - 3) - 1) = true := by
      have h2 : (k - 3) - 1 = k - 4 := by omega
      rw [h2]
      exact hw
    have hj0 : 0 < k - 3 := by omega
    exact class_card_eq_empty_of_boundary hn S hS4_123 hj (by omega) hj0 hmk (by decide)
  · rw [if_neg hw]
    have hmfalse : m ((k - 3) - 1) = false := by
      have h2 : (k - 3) - 1 = k - 4 := by omega
      rw [h2]
      cases h : m (k - 4) <;> simp_all
    have hvals : ∀ u : Fin S.card, tailVal S u =
        (if u.1 = 0 then 1 else if u.1 = 1 then 2 else 3) := by
      intro u
      have hu4 : u.1 < 3 := by have := u.2; omega
      have hfilter_u : (S.filter (· < (if u.1 = 0 then 1 else if u.1 = 1 then 2 else 3))).card = u.1 := by
        have hEq : S.filter (· < (if u.1 = 0 then 1 else if u.1 = 1 then 2 else 3)) =
            (if u.1 = 0 then ∅ else if u.1 = 1 then {1} else {1, 2}) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty, iff_false]
          by_cases h0 : u.1 = 0
          · norm_num [h0, hSdef, Finset.mem_insert, Finset.mem_singleton] <;> omega
          · by_cases h1 : u.1 = 1
            · norm_num [h0, h1, hSdef, Finset.mem_insert, Finset.mem_singleton] <;>
                constructor <;> intro h <;> omega
            · have h2 : u.1 = 2 := by omega
              norm_num [h0, h1, h2, hSdef, Finset.mem_insert, Finset.mem_singleton] <;>
                constructor <;> intro h <;> omega
        rw [hEq]
        by_cases h0 : u.1 = 0
        · simp [h0]
        · by_cases h1 : u.1 = 1
          · simp [h0, h1]
          · have h2 : u.1 = 2 := by omega
            simp [h0, h1, h2]
      have hfilter_tv : (S.filter (· < tailVal S u)).card = u.1 := by
        have hEq : S.filter (· < tailVal S u) =
            Finset.univ.image (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hyS, hylt⟩
            obtain ⟨d, hd⟩ := tailVal_surj S hyS
            have hdlt : d < u := by
              by_contra hge
              push Not at hge
              have hle : tailVal S u ≤ tailVal S d := by
                by_cases he : u = d
                · subst he
                  exact le_refl _
                · have hlt : u < d := by
                    show u < d
                    have h1 : u.1 ≤ d.1 := hge
                    have h2 : u ≠ d := he
                    have h3 : u.1 ≠ d.1 := fun h => h2 (Fin.ext h)
                    omega
                  exact le_of_lt (tailVal_strictMono S hlt)
              omega
            have hd' : d.1 < u.1 := hdlt
            exact ⟨⟨d.1, hd'⟩, by
              show tailVal S ⟨d.1, by have h2 := d.2; omega⟩ = y
              have he : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) = d := Fin.ext rfl
              rw [he, hd]⟩
          · rintro ⟨d, rfl⟩
            have hdlt : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) < u := by
              show d.1 < u.1
              exact d.2
            exact ⟨tailVal_mem S _, tailVal_strictMono S hdlt⟩
        rw [hEq]
        have hinj : Function.Injective (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          intro a b hab
          have h1 : tailVal S ⟨a.1, by have ha := a.2; omega⟩ =
              tailVal S ⟨b.1, by have hb := b.2; omega⟩ := hab
          have h2 : (⟨a.1, by have ha := a.2; omega⟩ : Fin S.card) =
              ⟨b.1, by have hb := b.2; omega⟩ :=
            (tailVal_strictMono S).injective h1
          have h3 : a.1 = b.1 := by
            have h2v := congrArg Fin.val h2
            exact h2v
          exact Fin.ext h3
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hmem : (if u.1 = 0 then 1 else if u.1 = 1 then 2 else 3) ∈ S := by
        by_cases h0 : u.1 = 0
        · simp [h0]
          decide
        · by_cases h1 : u.1 = 1
          · simp [h0, h1]
            decide
          · have h2 : u.1 = 2 := by omega
            simp [h0, h1, h2]
            decide
      have heq : tailVal S u = (if u.1 = 0 then 1 else if u.1 = 1 then 2 else 3) := by
        apply eq_of_card_filter_lt_eq (tailVal_mem S u) hmem
        rw [hfilter_tv, hfilter_u]
      exact heq
    have htailadj : ∀ b : Fin (S.card - 1), m ((k - 3) + b.1) = true →
        tailVal S ⟨b.1 + 1, by have hb2 := b.2; omega⟩ =
          tailVal S ⟨b.1, by have hb2 := b.2; omega⟩ + 1 := by
      intro b _
      have hb2 : b.1 < 2 := by have := b.2; omega
      have h1 := hvals ⟨b.1 + 1, by omega⟩
      have h2 := hvals ⟨b.1, by omega⟩
      rw [h1, h2]
      by_cases hb0 : b.1 = 0
      · simp only [hb0, if_true]
        norm_num
      · have hb1 : b.1 = 1 := by omega
        simp only [hb1, if_false, if_true]
        norm_num
    exact class_card_eq_A hn S hS4_123 hj hmfalse htailadj

lemma class0011_card {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) :
    (classSet m k n {2, 3}).card =
      if m (k - 3) = true then 0 else A m (k - 2) n (n - 4) := by
  classical
  set S : Finset ℕ := {2, 3} with hSdef
  have hScard : S.card = 2 := by decide
  have hj : (k - 2) + S.card = k := by omega
  by_cases hx : m (k - 3) = true
  · rw [if_pos hx]
    have hmk : m ((k - 2) - 1) = true := by
      have h2 : (k - 2) - 1 = k - 3 := by omega
      rw [h2]
      exact hx
    have hj0 : 0 < k - 2 := by omega
    exact class_card_eq_empty_of_boundary hn S hS4_23 hj (by omega) hj0 hmk (by decide)
  · rw [if_neg hx]
    have hmfalse : m ((k - 2) - 1) = false := by
      have h2 : (k - 2) - 1 = k - 3 := by omega
      rw [h2]
      cases h : m (k - 3) <;> simp_all
    have hvals : ∀ u : Fin S.card, tailVal S u =
        (if u.1 = 0 then 2 else 3) := by
      intro u
      have hu4 : u.1 < 2 := by have := u.2; omega
      have hfilter_u : (S.filter (· < (if u.1 = 0 then 2 else 3))).card = u.1 := by
        have hEq : S.filter (· < (if u.1 = 0 then 2 else 3)) =
            (if u.1 = 0 then ∅ else {2}) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          by_cases h0 : u.1 = 0
          · norm_num [h0, hSdef, Finset.mem_insert, Finset.mem_singleton] <;> omega
          · have h1 : u.1 = 1 := by omega
            norm_num [h0, h1, hSdef, Finset.mem_insert, Finset.mem_singleton] <;>
              constructor <;> intro h <;> omega
        rw [hEq]
        by_cases h0 : u.1 = 0
        · simp [h0]
        · have h1 : u.1 = 1 := by omega
          simp [h0, h1]
      have hfilter_tv : (S.filter (· < tailVal S u)).card = u.1 := by
        have hEq : S.filter (· < tailVal S u) =
            Finset.univ.image (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hyS, hylt⟩
            obtain ⟨d, hd⟩ := tailVal_surj S hyS
            have hdlt : d < u := by
              by_contra hge
              push Not at hge
              have hle : tailVal S u ≤ tailVal S d := by
                by_cases he : u = d
                · subst he
                  exact le_refl _
                · have hlt : u < d := by
                    show u < d
                    have h1 : u.1 ≤ d.1 := hge
                    have h2 : u ≠ d := he
                    have h3 : u.1 ≠ d.1 := fun h => h2 (Fin.ext h)
                    omega
                  exact le_of_lt (tailVal_strictMono S hlt)
              omega
            have hd' : d.1 < u.1 := hdlt
            exact ⟨⟨d.1, hd'⟩, by
              show tailVal S ⟨d.1, by have h2 := d.2; omega⟩ = y
              have he : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) = d := Fin.ext rfl
              rw [he, hd]⟩
          · rintro ⟨d, rfl⟩
            have hdlt : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) < u := by
              show d.1 < u.1
              exact d.2
            exact ⟨tailVal_mem S _, tailVal_strictMono S hdlt⟩
        rw [hEq]
        have hinj : Function.Injective (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          intro a b hab
          have h1 : tailVal S ⟨a.1, by have ha := a.2; omega⟩ =
              tailVal S ⟨b.1, by have hb := b.2; omega⟩ := hab
          have h2 : (⟨a.1, by have ha := a.2; omega⟩ : Fin S.card) =
              ⟨b.1, by have hb := b.2; omega⟩ :=
            (tailVal_strictMono S).injective h1
          have h3 : a.1 = b.1 := by
            have h2v := congrArg Fin.val h2
            exact h2v
          exact Fin.ext h3
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hmem : (if u.1 = 0 then 2 else 3) ∈ S := by
        by_cases h0 : u.1 = 0
        · simp [h0]
          decide
        · have h1 : u.1 = 1 := by omega
          simp [h0, h1]
          decide
      have heq : tailVal S u = (if u.1 = 0 then 2 else 3) := by
        apply eq_of_card_filter_lt_eq (tailVal_mem S u) hmem
        rw [hfilter_tv, hfilter_u]
      exact heq
    have htailadj : ∀ b : Fin (S.card - 1), m ((k - 2) + b.1) = true →
        tailVal S ⟨b.1 + 1, by have hb2 := b.2; omega⟩ =
          tailVal S ⟨b.1, by have hb2 := b.2; omega⟩ + 1 := by
      intro b _
      have hb2 : b.1 < 1 := by have := b.2; omega
      have h1 := hvals ⟨b.1 + 1, by omega⟩
      have h2 := hvals ⟨b.1, by omega⟩
      rw [h1, h2]
      have hb0 : b.1 = 0 := by omega
      simp only [hb0, if_true]
      norm_num
    exact class_card_eq_A hn S hS4_23 hj hmfalse htailadj

lemma class1110_card {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) :
    (classSet m k n {0, 1, 2}).card =
      if m (k - 4) = true then E m (k - 3) n (n - 4) else A m (k - 3) n (n - 4) := by
  classical
  set S : Finset ℕ := {0, 1, 2} with hSdef
  have hScard : S.card = 3 := by decide
  have hj : (k - 3) + S.card = k := by omega
  have htv0 : ∀ b : Fin S.card, (Fin.natAdd (k - 3) b).1 = k - 3 → tailVal S b = 0 := by
    intro b hb
    have hb0 : b.1 = 0 := by
      have h2 : (Fin.natAdd (k - 3) b).1 = (k - 3) + b.1 := Fin.val_natAdd (k - 3) b
      omega
    have h0S : (0 : ℕ) ∈ S := by decide
    exact tailVal_zero_of_mem_zero h0S b hb0
  have hvals : ∀ u : Fin S.card, tailVal S u = u.1 := by
    intro u
    have hu4 : u.1 < 3 := by have := u.2; omega
    have hmem : u.1 ∈ S := by
      simp only [hSdef, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hfilter_u : (S.filter (· < u.1)).card = u.1 := by
      have hEq : S.filter (· < u.1) = Finset.range u.1 := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hyS, hylt⟩
          exact hylt
        · intro hylt
          have hy4 : y < 3 := by omega
          have hyS : y ∈ S := by
            simp only [hSdef, Finset.mem_insert, Finset.mem_singleton]
            omega
          exact ⟨hyS, hylt⟩
      rw [hEq, Finset.card_range]
    have hfilter_tv : (S.filter (· < tailVal S u)).card = u.1 := by
      have hEq : S.filter (· < tailVal S u) =
          Finset.univ.image (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hyS, hylt⟩
          obtain ⟨d, hd⟩ := tailVal_surj S hyS
          have hdlt : d < u := by
            by_contra hge
            push Not at hge
            have hle : tailVal S u ≤ tailVal S d := by
              by_cases he : u = d
              · subst he
                exact le_refl _
              · have hlt : u < d := by
                  show u < d
                  have h1 : u.1 ≤ d.1 := hge
                  have h2 : u ≠ d := he
                  have h3 : u.1 ≠ d.1 := fun h => h2 (Fin.ext h)
                  omega
                exact le_of_lt (tailVal_strictMono S hlt)
            omega
          have hd' : d.1 < u.1 := hdlt
          exact ⟨⟨d.1, hd'⟩, by
            show tailVal S ⟨d.1, by have h2 := d.2; omega⟩ = y
            have he : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) = d := Fin.ext rfl
            rw [he, hd]⟩
        · rintro ⟨d, rfl⟩
          have hdlt : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) < u := by
            show d.1 < u.1
            exact d.2
          exact ⟨tailVal_mem S _, tailVal_strictMono S hdlt⟩
      rw [hEq]
      have hinj : Function.Injective (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
        intro a b hab
        have h1 : tailVal S ⟨a.1, by have ha := a.2; omega⟩ =
            tailVal S ⟨b.1, by have hb := b.2; omega⟩ := hab
        have h2 : (⟨a.1, by have ha := a.2; omega⟩ : Fin S.card) =
            ⟨b.1, by have hb := b.2; omega⟩ :=
          (tailVal_strictMono S).injective h1
        have h3 : a.1 = b.1 := by
          have h2v := congrArg Fin.val h2
          exact h2v
        exact Fin.ext h3
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have heq : tailVal S u = u.1 := by
      apply eq_of_card_filter_lt_eq (tailVal_mem S u) hmem
      rw [hfilter_tv, hfilter_u]
    exact heq
  have htailadj : ∀ b : Fin (S.card - 1), m ((k - 3) + b.1) = true →
      tailVal S ⟨b.1 + 1, by have hb2 := b.2; omega⟩ =
        tailVal S ⟨b.1, by have hb2 := b.2; omega⟩ + 1 := by
    intro b _
    have hb2 : b.1 < 2 := by have := b.2; omega
    have h1 := hvals ⟨b.1 + 1, by omega⟩
    have h2 := hvals ⟨b.1, by omega⟩
    rw [h1, h2]
  by_cases hw : m (k - 4) = true
  · rw [if_pos hw]
    have hmk : m ((k - 3) - 1) = true := by
      have h2 : (k - 3) - 1 = k - 4 := by omega
      rw [h2]
      exact hw
    have hj0 : 0 < k - 3 := by omega
    exact class_card_eq_E hn S hS4_012 hj (by omega) (by decide) hj0 hmk htailadj htv0
  · rw [if_neg hw]
    have hmfalse : m ((k - 3) - 1) = false := by
      have h2 : (k - 3) - 1 = k - 4 := by omega
      rw [h2]
      cases h : m (k - 4) <;> simp_all
    exact class_card_eq_A hn S hS4_012 hj hmfalse htailadj

lemma class1100_card {n k : ℕ} (hn : 4 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n) :
    (classSet m k n {1, 2}).card =
      if m (k - 3) = true then 0 else A m (k - 2) n (n - 4) := by
  classical
  set S : Finset ℕ := {1, 2} with hSdef
  have hScard : S.card = 2 := by decide
  have hj : (k - 2) + S.card = k := by omega
  by_cases hx : m (k - 3) = true
  · rw [if_pos hx]
    have hmk : m ((k - 2) - 1) = true := by
      have h2 : (k - 2) - 1 = k - 3 := by omega
      rw [h2]
      exact hx
    have hj0 : 0 < k - 2 := by omega
    exact class_card_eq_empty_of_boundary hn S hS4_12 hj (by omega) hj0 hmk (by decide)
  · rw [if_neg hx]
    have hmfalse : m ((k - 2) - 1) = false := by
      have h2 : (k - 2) - 1 = k - 3 := by omega
      rw [h2]
      cases h : m (k - 3) <;> simp_all
    have hvals : ∀ u : Fin S.card, tailVal S u =
        (if u.1 = 0 then 1 else 2) := by
      intro u
      have hu4 : u.1 < 2 := by have := u.2; omega
      have hfilter_u : (S.filter (· < (if u.1 = 0 then 1 else 2))).card = u.1 := by
        have hEq : S.filter (· < (if u.1 = 0 then 1 else 2)) =
            (if u.1 = 0 then ∅ else {1}) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          by_cases h0 : u.1 = 0
          · norm_num [h0, hSdef, Finset.mem_insert, Finset.mem_singleton] <;> omega
          · have h1 : u.1 = 1 := by omega
            norm_num [h0, h1, hSdef, Finset.mem_insert, Finset.mem_singleton] <;>
              constructor <;> intro h <;> omega
        rw [hEq]
        by_cases h0 : u.1 = 0
        · simp [h0]
        · have h1 : u.1 = 1 := by omega
          simp [h0, h1]
      have hfilter_tv : (S.filter (· < tailVal S u)).card = u.1 := by
        have hEq : S.filter (· < tailVal S u) =
            Finset.univ.image (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hyS, hylt⟩
            obtain ⟨d, hd⟩ := tailVal_surj S hyS
            have hdlt : d < u := by
              by_contra hge
              push Not at hge
              have hle : tailVal S u ≤ tailVal S d := by
                by_cases he : u = d
                · subst he
                  exact le_refl _
                · have hlt : u < d := by
                    show u < d
                    have h1 : u.1 ≤ d.1 := hge
                    have h2 : u ≠ d := he
                    have h3 : u.1 ≠ d.1 := fun h => h2 (Fin.ext h)
                    omega
                  exact le_of_lt (tailVal_strictMono S hlt)
              omega
            have hd' : d.1 < u.1 := hdlt
            exact ⟨⟨d.1, hd'⟩, by
              show tailVal S ⟨d.1, by have h2 := d.2; omega⟩ = y
              have he : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) = d := Fin.ext rfl
              rw [he, hd]⟩
          · rintro ⟨d, rfl⟩
            have hdlt : (⟨d.1, by have h2 := d.2; omega⟩ : Fin S.card) < u := by
              show d.1 < u.1
              exact d.2
            exact ⟨tailVal_mem S _, tailVal_strictMono S hdlt⟩
        rw [hEq]
        have hinj : Function.Injective (fun d : Fin u.1 => tailVal S ⟨d.1, by have hd := d.2; omega⟩) := by
          intro a b hab
          have h1 : tailVal S ⟨a.1, by have ha := a.2; omega⟩ =
              tailVal S ⟨b.1, by have hb := b.2; omega⟩ := hab
          have h2 : (⟨a.1, by have ha := a.2; omega⟩ : Fin S.card) =
              ⟨b.1, by have hb := b.2; omega⟩ :=
            (tailVal_strictMono S).injective h1
          have h3 : a.1 = b.1 := by
            have h2v := congrArg Fin.val h2
            exact h2v
          exact Fin.ext h3
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hmem : (if u.1 = 0 then 1 else 2) ∈ S := by
        by_cases h0 : u.1 = 0
        · simp [h0]
          decide
        · have h1 : u.1 = 1 := by omega
          simp [h0, h1]
          decide
      have heq : tailVal S u = (if u.1 = 0 then 1 else 2) := by
        apply eq_of_card_filter_lt_eq (tailVal_mem S u) hmem
        rw [hfilter_tv, hfilter_u]
      exact heq
    have htailadj : ∀ b : Fin (S.card - 1), m ((k - 2) + b.1) = true →
        tailVal S ⟨b.1 + 1, by have hb2 := b.2; omega⟩ =
          tailVal S ⟨b.1, by have hb2 := b.2; omega⟩ + 1 := by
      intro b _
      have hb2 : b.1 < 1 := by have := b.2; omega
      have hb0 : b.1 = 0 := by omega
      have h1 := hvals ⟨b.1 + 1, by omega⟩
      have h2 := hvals ⟨b.1, by omega⟩
      rw [h1, h2]
      norm_num [hb0]
    exact class_card_eq_A hn S hS4_12 hj hmfalse htailadj

end LehmerHomomesy
