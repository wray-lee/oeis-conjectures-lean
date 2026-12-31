import Proofs.UnitDom
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

/-!
# Squarefree moduli where domination and total domination differ

Answers Open problem 1 of Du and Gan (Axioms 14 (2025), 399) in the negative: for every prime
`p ≥ 11` and `n = 2 * 3 * 5 * 7 * p`, the unit graph of `ZMod n` has a dominating set of size
`13`, while its total domination number is `14`.
-/

namespace UnitDom

open Finset Cardinal

section Cover

variable {α : Type*} [DecidableEq α] {β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- At most three points are covered by one value in each of three coordinates. -/
theorem cover3 [Inhabited β] [Inhabited γ] [Inhabited δ] (g : α → β) (h : α → γ) (k : α → δ)
    (T : Finset α) (hT : T.card ≤ 3) : ∃ b c e, ∀ x ∈ T, g x = b ∨ h x = c ∨ k x = e := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨default, default, default, by simp⟩
  have h2 : (T.erase u).card ≤ 2 := by rw [card_erase_of_mem hu]; omega
  rcases (T.erase u).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · refine ⟨g u, default, default, fun x hx => Or.inl ?_⟩
    by_cases hxu : x = u
    · rw [hxu]
    · have : x ∈ T.erase u := mem_erase.2 ⟨hxu, hx⟩
      simp [h0] at this
  have h1 : ((T.erase u).erase v).card ≤ 1 := by rw [card_erase_of_mem hv]; omega
  have key : ∀ w ∈ (T.erase u).erase v, ∀ x ∈ T, x = u ∨ x = v ∨ x = w := by
    intro w hw x hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    by_cases hxv : x = v
    · exact Or.inr (Or.inl hxv)
    exact Or.inr (Or.inr (card_le_one.1 h1 x (mem_erase.2 ⟨hxv, mem_erase.2 ⟨hxu, hx⟩⟩) w hw))
  rcases ((T.erase u).erase v).eq_empty_or_nonempty with h3 | ⟨w, hw⟩
  · refine ⟨g u, h v, default, fun x hx => ?_⟩
    by_cases hxu : x = u
    · exact Or.inl (by rw [hxu])
    by_cases hxv : x = v
    · exact Or.inr (Or.inl (by rw [hxv]))
    have : x ∈ (T.erase u).erase v := mem_erase.2 ⟨hxv, mem_erase.2 ⟨hxu, hx⟩⟩
    simp [h3] at this
  · refine ⟨g u, h v, k w, fun x hx => ?_⟩
    rcases key w hw x hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Four points, two of which share a value in the first coordinate. -/
theorem cover4 [Inhabited γ] [Inhabited δ] [Inhabited β] (g : α → β) (h : α → γ) (k : α → δ)
    (T : Finset α) (hT : T.card ≤ 4) {u v : α} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
    (e : g u = g v) : ∃ b c d, ∀ x ∈ T, g x = b ∨ h x = c ∨ k x = d := by
  have hv' : v ∈ T.erase u := mem_erase.2 ⟨huv.symm, hv⟩
  have h2 : ((T.erase u).erase v).card ≤ 2 := by
    rw [card_erase_of_mem hv', card_erase_of_mem hu]; omega
  have key : ∃ c d, ∀ x ∈ (T.erase u).erase v, h x = c ∨ k x = d := by
    rcases ((T.erase u).erase v).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · exact ⟨default, default, by simp [h0]⟩
    have h1 : (((T.erase u).erase v).erase p).card ≤ 1 := by rw [card_erase_of_mem hp]; omega
    rcases (((T.erase u).erase v).erase p).eq_empty_or_nonempty with h3 | ⟨q, hq⟩
    · refine ⟨h p, default, fun x hx => Or.inl ?_⟩
      by_cases hxp : x = p
      · rw [hxp]
      have : x ∈ ((T.erase u).erase v).erase p := mem_erase.2 ⟨hxp, hx⟩
      simp [h3] at this
    refine ⟨h p, k q, fun x hx => ?_⟩
    by_cases hxp : x = p
    · exact Or.inl (by rw [hxp])
    exact Or.inr (by rw [card_le_one.1 h1 x (mem_erase.2 ⟨hxp, hx⟩) q hq])
  obtain ⟨c, d, hcd⟩ := key
  refine ⟨g u, c, d, fun x hx => ?_⟩
  by_cases hxu : x = u
  · exact Or.inl (by rw [hxu])
  by_cases hxv : x = v
  · exact Or.inl (by rw [hxv, e])
  exact Or.inr (hcd x (mem_erase.2 ⟨hxv, mem_erase.2 ⟨hxu, hx⟩⟩))

end Cover

/-- Six points of `ZMod 3 × ZMod 5 × ZMod 7 × δ` can all be met by a single point. -/
theorem cover6 {α δ : Type*} [Inhabited δ] [DecidableEq δ] (f : α → ZMod 3) (g : α → ZMod 5) (h : α → ZMod 7)
    (k : α → δ) (S : Finset α) (hS : S.card ≤ 6) :
    ∃ a b c d, ∀ x ∈ S, f x = a ∨ g x = b ∨ h x = c ∨ k x = d := by
  classical
  have rest : ∀ a, (S.filter (fun x => ¬ f x = a)).card ≤ 3 →
      ∃ a b c d, ∀ x ∈ S, f x = a ∨ g x = b ∨ h x = c ∨ k x = d := by
    intro a ha
    obtain ⟨b, c, d, H⟩ := cover3 g h k _ ha
    refine ⟨a, b, c, d, fun x hx => ?_⟩
    by_cases e : f x = a
    · exact Or.inl e
    · exact Or.inr (H x (mem_filter.2 ⟨hx, e⟩))
  have split : ∀ a, (S.filter (fun x => f x = a)).card + (S.filter (fun x => ¬ f x = a)).card
      = S.card := fun a => card_filter_add_card_filter_not _
  have total : S.card = (S.filter (fun x => f x = 0)).card + (S.filter (fun x => f x = 1)).card
      + (S.filter (fun x => f x = 2)).card := by
    have := card_eq_sum_card_fiberwise (s := S) (t := (univ : Finset (ZMod 3))) (f := f)
      (fun _ _ => mem_univ _)
    rw [this]
    exact Fin.sum_univ_three (fun a => (S.filter (fun x => f x = (show ZMod 3 from a))).card)
  by_cases h3 : S.card ≤ 3
  · exact rest 0 (le_trans (card_filter_le _ _) h3)
  by_cases hbig : ∃ a, 3 ≤ (S.filter (fun x => f x = a)).card
  · obtain ⟨a, ha⟩ := hbig
    have := split a
    exact rest a (by omega)
  simp only [not_exists, not_le] at hbig
  have b0 := hbig 0
  have b1 := hbig 1
  have b2 := hbig 2
  by_cases h5 : S.card ≤ 5
  · have : ∃ a, 2 ≤ (S.filter (fun x => f x = a)).card := by
      by_contra hc
      simp only [not_exists, not_le] at hc
      have := hc 0
      have := hc 1
      have := hc 2
      omega
    obtain ⟨a, ha⟩ := this
    have := split a
    exact rest a (by omega)
  have two : ∀ a : ZMod 3, (S.filter (fun x => f x = a)).card = 2 := by
    intro a
    have : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rcases this with rfl | rfl | rfl <;> omega
  have four : ∀ a : ZMod 3, (S.filter (fun x => ¬ f x = a)).card ≤ 4 := by
    intro a
    have := split a
    have := two a
    omega
  by_contra no
  have inj : Set.InjOn g S := by
    intro u hu v hv e
    by_contra huv
    have third : ∀ p q : ZMod 3, ∃ a, p ≠ a ∧ q ≠ a := by decide
    obtain ⟨a, hua, hva⟩ := third (f u) (f v)
    obtain ⟨b, c, d, H⟩ := cover4 g h k _ (four a) (mem_filter.2 ⟨hu, hua⟩)
      (mem_filter.2 ⟨hv, hva⟩) huv e
    refine no ⟨a, b, c, d, fun x hx => ?_⟩
    by_cases ex : f x = a
    · exact Or.inl ex
    · exact Or.inr (H x (mem_filter.2 ⟨hx, ex⟩))
  have := card_le_card_of_injOn g (t := (univ : Finset (ZMod 5))) (fun _ _ => mem_univ _) inj
  rw [card_univ, ZMod.card] at this
  omega

section Congr

variable {R S : Type} [Ring R] [Ring S]

theorem adj_map (e : R ≃+* S) {x y : R} (h : (unitGraph R).Adj x y) :
    (unitGraph S).Adj (e x) (e y) :=
  ⟨fun c => h.1 (e.injective c), by rw [← map_add]; exact h.2.map e⟩

theorem isDom_image (e : R ≃+* S) {D : Set R} (h : IsDom D) : IsDom (e '' D) := by
  intro x hx
  obtain ⟨d, hd, ha⟩ := h (e.symm x) (fun c => hx ⟨_, c, e.apply_symm_apply x⟩)
  exact ⟨e d, ⟨d, hd, rfl⟩, by simpa using adj_map e ha⟩

theorem isTotalDom_image (e : R ≃+* S) {D : Set R} (h : IsTotalDom D) : IsTotalDom (e '' D) := by
  intro x
  obtain ⟨d, hd, ha⟩ := h (e.symm x)
  exact ⟨e d, ⟨d, hd, rfl⟩, by simpa using adj_map e ha⟩

end Congr

/-- Labels of the dominating set; the last coordinate is read with the sign of the first. -/
def L13 : List (ZMod 2 × ZMod 3 × ZMod 5 × ZMod 7 × ℕ) :=
  [(1, 0, 2, 1, 5), (1, 1, 0, 4, 6), (0, 0, 4, 3, 4), (0, 1, 0, 0, 5), (1, 2, 1, 2, 3), (0, 2, 2, 5, 9), (1, 1, 4, 0, 4), (1, 0, 3, 6, 8), (0, 1, 3, 1, 2), (1, 2, 1, 3, 9), (0, 0, 1, 4, 3), (1, 2, 2, 4, 3), (0, 2, 4, 2, 7)]

/-- Labels of one half of the total dominating set. -/
def L7 : List (ZMod 3 × ZMod 5 × ZMod 7 × ℕ) :=
  [(0, 0, 2, 1), (2, 1, 1, 3), (0, 1, 0, 5), (0, 3, 1, 3), (2, 3, 4, 2), (1, 4, 3, 7), (2, 0, 5, 4)]

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem L13_check : ∀ (a : ZMod 2) (b : ZMod 3) (c : ZMod 5) (d : ZMod 7), ∀ k ∈ List.range 12,
    (∃ t ∈ L13, t.1 = a ∧ t.2.1 = b ∧ t.2.2.1 = c ∧ t.2.2.2.1 = d ∧ t.2.2.2.2 = k) ∨
    ∃ t ∈ L13, a + t.1 ≠ 0 ∧ b + t.2.1 ≠ 0 ∧ c + t.2.2.1 ≠ 0 ∧ d + t.2.2.2.1 ≠ 0 ∧
      t.2.2.2.2 ≠ k := by decide +kernel

theorem L7_check : ∀ (b : ZMod 3) (c : ZMod 5) (d : ZMod 7), ∀ k ∈ List.range 12,
    ∃ t ∈ L7, b + t.1 ≠ 0 ∧ c + t.2.1 ≠ 0 ∧ d + t.2.2.1 ≠ 0 ∧ t.2.2.2 ≠ k := by decide +kernel

theorem L_bound : (∀ t ∈ L13, t.2.2.2.2 < 11) ∧ ∀ t ∈ L7, t.2.2.2 < 11 := by decide +kernel

variable (p : ℕ)

/-- The ring `ZMod 2 × ZMod 3 × ZMod 5 × ZMod 7 × ZMod p`. -/
abbrev P := (((ZMod 2 × ZMod 3) × ZMod 5) × ZMod 7) × ZMod p

/-- The sign attached to the parity coordinate. -/
def sg (a : ZMod 2) : ZMod p := if a = 0 then 1 else -1

/-- The vertex with the given residues and label. -/
def vert (a : ZMod 2) (b : ZMod 3) (c : ZMod 5) (d : ZMod 7) (k : ℕ) : P p :=
  ((((a, b), c), d), sg p a * k)

variable {p} [Fact p.Prime]

theorem sg_sq (a : ZMod 2) : sg p a * sg p a = 1 := by
  unfold sg; split <;> ring

theorem sg_opp {a a' : ZMod 2} (h : a + a' ≠ 0) : sg p a' = -sg p a := by
  have key : ∀ a a' : ZMod 2, a + a' ≠ 0 → (a = 0 ∧ a' ≠ 0) ∨ (a ≠ 0 ∧ a' = 0) := by decide
  unfold sg
  rcases key a a' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos h2, neg_neg]

theorem isUnit_P (x : P p) : IsUnit x ↔ x.1.1.1.1 ≠ 0 ∧ x.1.1.1.2 ≠ 0 ∧ x.1.1.2 ≠ 0 ∧
    x.1.2 ≠ 0 ∧ x.2 ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have key : ∀ (q : ℕ) [Fact q.Prime] (y : ZMod q), IsUnit y ↔ y ≠ 0 := by
    intro q _ y
    exact isUnit_iff_ne_zero (G₀ := ZMod q)
  simp only [Prod.isUnit_iff, key 2, key 3, key 5, key 7, key p, and_assoc]

/-- Adjacency between a vertex and a labelled vertex of opposite parity. -/
theorem adj_vert {x : P p} {a : ZMod 2} {b : ZMod 3} {c : ZMod 5} {d : ZMod 7} {k : ℕ}
    (h1 : x.1.1.1.1 + a ≠ 0) (h2 : x.1.1.1.2 + b ≠ 0) (h3 : x.1.1.2 + c ≠ 0)
    (h4 : x.1.2 + d ≠ 0) (h5 : sg p x.1.1.1.1 * x.2 ≠ k) :
    (unitGraph (P p)).Adj x (vert p a b c d k) := by
  refine ⟨fun e => ?_, (isUnit_P _).2 ⟨h1, h2, h3, h4, fun e => h5 ?_⟩⟩
  · apply h1
    rw [e]
    exact CharTwo.add_self_eq_zero a
  · change x.2 + sg p a * (k : ZMod p) = 0 at e
    rw [sg_opp h1, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at e
    rw [e, ← mul_assoc, sg_sq, one_mul]

theorem label (hp : 11 ≤ p) (y : ZMod p) :
    ∃ k ∈ List.range 12, (k < 11 → y = (k : ZMod p)) ∧
      ∀ n : ℕ, n < 11 → y = (n : ZMod p) → n = k := by
  by_cases h : ∃ n : ℕ, n < 11 ∧ y = (n : ZMod p)
  · obtain ⟨n, hn, e⟩ := h
    refine ⟨n, List.mem_range.2 (by omega), fun _ => e, fun m hm e' => ?_⟩
    have : NeZero p := ⟨by omega⟩
    have := congrArg ZMod.val (e'.symm.trans e)
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  · exact ⟨11, by simp, fun c => absurd c (lt_irrefl _), fun n hn e => absurd ⟨n, hn, e⟩ h⟩

variable (p) in
/-- The dominating set. -/
def E13 : List (P p) := L13.map fun t => vert p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

variable (p) in
/-- The total dominating set. -/
def E14 : List (P p) := ([0, 1] : List (ZMod 2)).flatMap fun a =>
  L7.map fun t => vert p a t.1 t.2.1 t.2.2.1 t.2.2.2

theorem isDom_E13 (hp : 11 ≤ p) : IsDom {x : P p | x ∈ E13 p} := by
  intro x hx
  obtain ⟨k, hk, hk1, hk2⟩ := label hp (sg p x.1.1.1.1 * x.2)
  rcases L13_check x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 k hk with
    ⟨t, ht, e1, e2, e3, e4, e5⟩ | ⟨t, ht, h1, h2, h3, h4, h5⟩
  · refine absurd (List.mem_map.2 ⟨t, ht, ?_⟩) hx
    have hy := hk1 (e5 ▸ L_bound.1 t ht)
    have hx2 : x.2 = sg p x.1.1.1.1 * (k : ZMod p) := by rw [← hy, ← mul_assoc, sg_sq, one_mul]
    rw [e1, e2, e3, e4, e5]
    unfold vert
    rw [← hx2]
  · refine ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, adj_vert h1 h2 h3 h4 fun e => h5 ?_⟩
    exact hk2 _ (L_bound.1 t ht) e

theorem isTotalDom_E14 (hp : 11 ≤ p) : IsTotalDom {x : P p | x ∈ E14 p} := by
  intro x
  obtain ⟨k, hk, -, hk2⟩ := label hp (sg p x.1.1.1.1 * x.2)
  obtain ⟨t, ht, h2, h3, h4, h5⟩ := L7_check x.1.1.1.2 x.1.1.2 x.1.2 k hk
  have flip : ∀ a : ZMod 2, a + (1 - a) ≠ 0 ∧ 1 - a ∈ ([0, 1] : List (ZMod 2)) := by decide
  refine ⟨_, List.mem_flatMap.2 ⟨_, (flip x.1.1.1.1).2, List.mem_map.2 ⟨t, ht, rfl⟩⟩,
    adj_vert (flip _).1 h2 h3 h4 fun e => h5 ?_⟩
  exact hk2 _ (L_bound.2 t ht) e

/-- Every total dominating set has at least 14 elements. -/
theorem fourteen_le (D : Finset (P p)) (hD : IsTotalDom (D : Set (P p))) : 14 ≤ D.card := by
  classical
  have half : ∀ t : ZMod 2, 7 ≤ (D.filter (fun d => d.1.1.1.1 = t)).card := by
    intro t
    by_contra hc
    obtain ⟨a, b, c, d, H⟩ := cover6 (fun y : P p => y.1.1.1.2) (fun y => y.1.1.2)
      (fun y => y.1.2) (fun y => y.2) (D.filter (fun d => d.1.1.1.1 = t)) (by omega)
    obtain ⟨y, hy, -, hu⟩ := hD ((((1 - t, -a), -b), -c), -d)
    obtain ⟨h1, h2, h3, h4, h5⟩ := (isUnit_P _).1 hu
    change 1 - t + y.1.1.1.1 ≠ 0 at h1
    change -a + y.1.1.1.2 ≠ 0 at h2
    change -b + y.1.1.2 ≠ 0 at h3
    change -c + y.1.2 ≠ 0 at h4
    change -d + y.2 ≠ 0 at h5
    have hyt : y.1.1.1.1 = t := by
      have : ∀ s t : ZMod 2, 1 - t + s ≠ 0 → s = t := by decide
      exact this _ _ h1
    rcases H y (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hy, hyt⟩) with e | e | e | e
    · exact h2 (by rw [e, neg_add_cancel])
    · exact h3 (by rw [e, neg_add_cancel])
    · exact h4 (by rw [e, neg_add_cancel])
    · exact h5 (by rw [e, neg_add_cancel])
  have split := Finset.card_eq_sum_card_fiberwise (s := D) (t := (Finset.univ : Finset (ZMod 2)))
    (f := fun d => d.1.1.1.1) (fun _ _ => Finset.mem_univ _)
  have two : D.card = (D.filter (fun d => d.1.1.1.1 = 0)).card
      + (D.filter (fun d => d.1.1.1.1 = 1)).card := by
    rw [split]
    exact Fin.sum_univ_two (fun t => (D.filter (fun d => d.1.1.1.1 = (show ZMod 2 from t))).card)
  have := half 0
  have := half 1
  omega

theorem mk_list_le (l : List (P p)) : Cardinal.mk {x : P p | x ∈ l} ≤ l.length := by
  classical
  rw [show {x : P p | x ∈ l} = (l.toFinset : Set (P p)) by ext; simp]
  calc Cardinal.mk (l.toFinset : Set (P p)) = (l.toFinset.card : Cardinal) := mk_coe_finset
    _ ≤ (l.length : Cardinal) := by exact_mod_cast l.toFinset_card_le

theorem totalDomNum_P (hp : 11 ≤ p) : totalDomNum (P p) = 14 := by
  have lower : ∀ D : Set (P p), IsTotalDom D → 14 ≤ #D := by
    intro D hD
    have : NeZero p := ⟨by omega⟩
    have hf : IsTotalDom (D.toFinite.toFinset : Set (P p)) := by rwa [Set.Finite.coe_toFinset]
    calc (14 : Cardinal) ≤ (D.toFinite.toFinset.card : Cardinal) := by
          exact_mod_cast fourteen_le _ hf
      _ = #(D.toFinite.toFinset : Set (P p)) := by rw [← mk_coe_finset]; rfl
      _ = #D := by rw [Set.Finite.coe_toFinset]
  have h14 : (E14 p).length = 14 := rfl
  have up : Cardinal.mk {x : P p | x ∈ E14 p} ≤ 14 := (mk_list_le _).trans (by rw [h14]; rfl)
  have mem : Cardinal.mk {x : P p | x ∈ E14 p} ∈ {c | ∃ D : Set (P p), IsTotalDom D ∧ #D = c} :=
    ⟨_, isTotalDom_E14 hp, rfl⟩
  refine le_antisymm ((csInf_le' mem).trans up) (le_csInf ⟨_, mem⟩ ?_)
  rintro c ⟨D, hD, rfl⟩
  exact lower D hD

theorem domNum_P (hp : 11 ≤ p) : domNum (P p) ≤ 13 := by
  have h13 : (E13 p).length = 13 := rfl
  have up : Cardinal.mk {x : P p | x ∈ E13 p} ≤ 13 := (mk_list_le _).trans (by rw [h13]; rfl)
  exact (csInf_le' ⟨_, isDom_E13 hp, rfl⟩ : domNum (P p) ≤ Cardinal.mk {x : P p | x ∈ E13 p}).trans up

theorem domNum_congr {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) : domNum R = domNum S := by
  unfold domNum
  congr 1
  ext c
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, isDom_image e hD, mk_image_eq e.injective⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, isDom_image e.symm hD, mk_image_eq e.symm.injective⟩

theorem totalDomNum_congr {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) :
    totalDomNum R = totalDomNum S := by
  unfold totalDomNum
  congr 1
  ext c
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, isTotalDom_image e hD, mk_image_eq e.injective⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, isTotalDom_image e.symm hD, mk_image_eq e.symm.injective⟩

/-- The Chinese remainder theorem for `n = 2 * 3 * 5 * 7 * p`. -/
noncomputable def crt (hp : 11 ≤ p) : ZMod (2 * 3 * 5 * 7 * p) ≃+* P p :=
  have cp : ∀ q : ℕ, q.Prime → q < 11 → Nat.Coprime q p := fun q hq hlt =>
    (Nat.coprime_primes hq Fact.out).2 (by omega)
  have h : Nat.Coprime (2 * 3 * 5 * 7) p :=
    (((cp 2 Nat.prime_two (by norm_num)).mul_left (cp 3 Nat.prime_three (by norm_num))).mul_left
      (cp 5 Nat.prime_five (by norm_num))).mul_left (cp 7 (by decide) (by norm_num))
  (ZMod.chineseRemainder h).trans <| RingEquiv.prodCongr
    ((ZMod.chineseRemainder (show Nat.Coprime (2 * 3 * 5) 7 by decide)).trans <|
      RingEquiv.prodCongr
        ((ZMod.chineseRemainder (show Nat.Coprime (2 * 3) 5 by decide)).trans <|
          RingEquiv.prodCongr (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide))
            (RingEquiv.refl _))
        (RingEquiv.refl _))
    (RingEquiv.refl _)

/-- **Open problem 1 of Du and Gan** has a negative answer for every `n = 2 * 3 * 5 * 7 * p`
with `p ≥ 11` prime. -/
theorem domNum_le_and_totalDomNum (hp : 11 ≤ p) :
    domNum (ZMod (2 * 3 * 5 * 7 * p)) ≤ 13 ∧ totalDomNum (ZMod (2 * 3 * 5 * 7 * p)) = 14 :=
  ⟨(domNum_congr (crt hp)).trans_le (domNum_P hp),
    (totalDomNum_congr (crt hp)).trans (totalDomNum_P hp)⟩

theorem domNum_lt_totalDomNum (hp : 11 ≤ p) :
    domNum (ZMod (2 * 3 * 5 * 7 * p)) < totalDomNum (ZMod (2 * 3 * 5 * 7 * p)) := by
  obtain ⟨h1, h2⟩ := domNum_le_and_totalDomNum hp
  rw [h2]
  exact lt_of_le_of_lt h1 (by exact_mod_cast (by norm_num : (13 : ℕ) < 14))

end UnitDom
