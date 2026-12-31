import Proofs.UnitDom
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# A squarefree modulus where domination and total domination differ

Answers Open problem 1 of Du and Gan (Axioms 14 (2025), 399) in the negative: for
`n = 2 * 3 * 5 * 7 * 11` the unit graph of `ZMod n` has a dominating set of size `13`,
while its total domination number is `14`.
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

/-- Six points of `ZMod 3 × ZMod 5 × ZMod 7 × ZMod 11` can all be met by a single point. -/
theorem cover6 {α : Type*} (f : α → ZMod 3) (g : α → ZMod 5) (h : α → ZMod 7)
    (k : α → ZMod 11) (S : Finset α) (hS : S.card ≤ 6) :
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

/-- The dominating set of size 13. -/
def D13 : Finset (ZMod 2310) :=
  {897, 445, 444, 280, 1031, 152, 469, 993, 1828, 101, 1026, 767, 1514}

/-- The total dominating set of size 14. -/
def D14 : Finset (ZMod 2310) :=
  {126, 304, 498, 806, 870, 893, 950, 1281, 1459, 1653, 1961, 2025, 2048, 2105}

theorem isUnit_iff_gcd (x : ZMod 2310) : IsUnit x ↔ Nat.gcd x.val 2310 = 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_iff_coprime _ _

set_option maxRecDepth 40000 in
theorem D13_check : ∀ n ∈ List.range 2310, (n : ZMod 2310) ∈ D13 ∨
    ∃ d ∈ D13, Nat.gcd ((n : ZMod 2310) + d).val 2310 = 1 := by decide +kernel

set_option maxRecDepth 40000 in
theorem D14_check : ∀ n ∈ List.range 2310, ∃ d ∈ D14,
    (n : ZMod 2310) ≠ d ∧ Nat.gcd ((n : ZMod 2310) + d).val 2310 = 1 := by decide +kernel

theorem isDom_D13 : IsDom (D13 : Set (ZMod 2310)) := by
  intro x hx
  have := D13_check x.val (List.mem_range.2 x.val_lt)
  rw [ZMod.natCast_zmod_val] at this
  rcases this with h | ⟨d, hd, h⟩
  · exact absurd (mem_coe.2 h) hx
  · refine ⟨d, mem_coe.2 hd, ?_, (isUnit_iff_gcd _).2 h⟩
    rintro rfl
    exact hx (mem_coe.2 hd)

theorem isTotalDom_D14 : IsTotalDom (D14 : Set (ZMod 2310)) := by
  intro x
  have := D14_check x.val (List.mem_range.2 x.val_lt)
  rw [ZMod.natCast_zmod_val] at this
  obtain ⟨d, hd, hne, h⟩ := this
  exact ⟨d, mem_coe.2 hd, hne, (isUnit_iff_gcd _).2 h⟩

/-- Every total dominating set of the unit graph of `ZMod 2310` has at least 14 elements. -/
theorem fourteen_le (D : Finset (ZMod 2310)) (hD : IsTotalDom (D : Set (ZMod 2310))) :
    14 ≤ D.card := by
  let π2 := ZMod.castHom (show 2 ∣ 2310 by norm_num) (ZMod 2)
  let π3 := ZMod.castHom (show 3 ∣ 2310 by norm_num) (ZMod 3)
  let π5 := ZMod.castHom (show 5 ∣ 2310 by norm_num) (ZMod 5)
  let π7 := ZMod.castHom (show 7 ∣ 2310 by norm_num) (ZMod 7)
  let π11 := ZMod.castHom (show 11 ∣ 2310 by norm_num) (ZMod 11)
  have crt : ∀ (a : ZMod 2) (b : ZMod 3) (c : ZMod 5) (d : ZMod 7) (e : ZMod 11),
      ∃ x : ZMod 2310, π2 x = a ∧ π3 x = b ∧ π5 x = c ∧ π7 x = d ∧ π11 x = e := by
    intro a b c d e
    refine ⟨1155 * (a.val : ZMod 2310) + 1540 * (b.val : ZMod 2310) + 1386 * (c.val : ZMod 2310)
      + 330 * (d.val : ZMod 2310) + 210 * (e.val : ZMod 2310), ?_⟩
    simp only [map_add, map_mul, map_natCast, map_ofNat, ZMod.natCast_zmod_val]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show (1155 : ZMod 2) = 1 by decide, show (1540 : ZMod 2) = 0 by decide,
        show (1386 : ZMod 2) = 0 by decide, show (330 : ZMod 2) = 0 by decide,
        show (210 : ZMod 2) = 0 by decide]; simp
    · rw [show (1155 : ZMod 3) = 0 by decide, show (1540 : ZMod 3) = 1 by decide,
        show (1386 : ZMod 3) = 0 by decide, show (330 : ZMod 3) = 0 by decide,
        show (210 : ZMod 3) = 0 by decide]; simp
    · rw [show (1155 : ZMod 5) = 0 by decide, show (1540 : ZMod 5) = 0 by decide,
        show (1386 : ZMod 5) = 1 by decide, show (330 : ZMod 5) = 0 by decide,
        show (210 : ZMod 5) = 0 by decide]; simp
    · rw [show (1155 : ZMod 7) = 0 by decide, show (1540 : ZMod 7) = 0 by decide,
        show (1386 : ZMod 7) = 0 by decide, show (330 : ZMod 7) = 1 by decide,
        show (210 : ZMod 7) = 0 by decide]; simp
    · rw [show (1155 : ZMod 11) = 0 by decide, show (1540 : ZMod 11) = 0 by decide,
        show (1386 : ZMod 11) = 0 by decide, show (330 : ZMod 11) = 0 by decide,
        show (210 : ZMod 11) = 1 by decide]; simp
  have zero : ∀ {p : ℕ} [Fact (1 < p)] (π : ZMod 2310 →+* ZMod p) (x d : ZMod 2310),
      IsUnit (x + d) → π x = -π d → False := by
    intro p _ π x d hu e
    exact (hu.map π).ne_zero (by rw [map_add, e, neg_add_cancel])
  have : Fact (1 < 3) := ⟨by norm_num⟩
  have : Fact (1 < 5) := ⟨by norm_num⟩
  have : Fact (1 < 7) := ⟨by norm_num⟩
  have : Fact (1 < 11) := ⟨by norm_num⟩
  have half : ∀ t : ZMod 2, 7 ≤ (D.filter (fun d => π2 d = t)).card := by
    intro t
    by_contra hc
    obtain ⟨a, b, c, d, H⟩ := cover6 (fun y => π3 y) (fun y => π5 y) (fun y => π7 y)
      (fun y => π11 y) (D.filter (fun d => π2 d = t)) (by omega)
    obtain ⟨x, x2, x3, x5, x7, x11⟩ := crt (1 - t) (-a) (-b) (-c) (-d)
    obtain ⟨y, hy, -, hu⟩ := hD x
    have hyt : π2 y = t := by
      have h0 : π2 (x + y) ≠ 0 := (hu.map π2).ne_zero
      rw [map_add, x2] at h0
      have : ∀ s t : ZMod 2, 1 - t + s ≠ 0 → s = t := by decide
      exact this _ _ h0
    rcases H y (mem_filter.2 ⟨mem_coe.1 hy, hyt⟩) with e | e | e | e
    · exact zero π3 x y hu (by rw [x3, e])
    · exact zero π5 x y hu (by rw [x5, e])
    · exact zero π7 x y hu (by rw [x7, e])
    · exact zero π11 x y hu (by rw [x11, e])
  have split := card_eq_sum_card_fiberwise (s := D) (t := (univ : Finset (ZMod 2))) (f := π2)
    (fun _ _ => mem_univ _)
  have two : D.card = (D.filter (fun d => π2 d = 0)).card + (D.filter (fun d => π2 d = 1)).card := by
    rw [split]
    exact Fin.sum_univ_two (fun t => (D.filter (fun d => π2 d = (show ZMod 2 from t))).card)
  have := half 0
  have := half 1
  omega

theorem totalDomNum_2310 : totalDomNum (ZMod 2310) = 14 := by
  have h14 : D14.card = 14 := by decide +kernel
  have mem : (14 : Cardinal) ∈ {c | ∃ D : Set (ZMod 2310), IsTotalDom D ∧ #D = c} :=
    ⟨_, isTotalDom_D14, by simp [h14]⟩
  refine le_antisymm (csInf_le' mem) (le_csInf ⟨_, mem⟩ ?_)
  rintro c ⟨D, hD, rfl⟩
  classical
  have hf : IsTotalDom (D.toFinite.toFinset : Set (ZMod 2310)) := by rwa [Set.Finite.coe_toFinset]
  have := fourteen_le _ hf
  calc (14 : Cardinal) ≤ (D.toFinite.toFinset.card : Cardinal) := by exact_mod_cast this
    _ = #(D.toFinite.toFinset : Set (ZMod 2310)) := by rw [← mk_coe_finset]; rfl
    _ = #D := by rw [Set.Finite.coe_toFinset]

theorem domNum_2310_le : domNum (ZMod 2310) ≤ 13 := by
  have h13 : D13.card = 13 := by decide +kernel
  exact csInf_le' ⟨_, isDom_D13, by simp [h13]⟩

/-- **Open problem 1 of Du and Gan** has a negative answer at `n = 2 * 3 * 5 * 7 * 11`. -/
theorem domNum_lt_totalDomNum_2310 :
    domNum (ZMod (2 * 3 * 5 * 7 * 11)) < totalDomNum (ZMod (2 * 3 * 5 * 7 * 11)) := by
  change domNum (ZMod 2310) < totalDomNum (ZMod 2310)
  rw [totalDomNum_2310]
  exact lt_of_le_of_lt domNum_2310_le (by exact_mod_cast (by norm_num : (13 : ℕ) < 14))

end UnitDom
