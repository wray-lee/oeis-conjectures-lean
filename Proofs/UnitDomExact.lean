import Proofs.UnitDomZ
import Mathlib.GroupTheory.Perm.Fin

/-!
# The exact domination number for `n = 2 * 3 * 5 * 7 * p`

For every prime `p ≥ 11` the domination number of the unit graph of `ZMod (210 * p)` is `13`.
-/

namespace UnitDom

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The four odd coordinates. -/
abbrev Q (p : ℕ) := ZMod 3 × ZMod 5 × ZMod 7 × ZMod p

/-- `x` agrees with every point of `S` in at least one coordinate. -/
def Meets (S : Finset (Q p)) (x : Q p) : Prop :=
  ∀ s ∈ S, x.1 = s.1 ∨ x.2.1 = s.2.1 ∨ x.2.2.1 = s.2.2.1 ∨ x.2.2.2 = s.2.2.2

theorem exists_two (R : Finset (Q p)) (h : R.card ≤ 2) : ∃ r s, ∀ x ∈ R, x = r ∨ x = s := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact ⟨0, 0, by simp⟩
  have h1 : (R.erase r).card ≤ 1 := by rw [card_erase_of_mem hr]; omega
  rcases (R.erase r).eq_empty_or_nonempty with h0 | ⟨s, hs⟩
  · refine ⟨r, r, fun x hx => Or.inl (by_contra fun c => ?_)⟩
    have : x ∈ R.erase r := mem_erase.2 ⟨c, hx⟩
    simp [h0] at this
  refine ⟨r, s, fun x hx => ?_⟩
  by_cases c : x = r
  · exact Or.inl c
  exact Or.inr (card_le_one.1 h1 x (mem_erase.2 ⟨c, hx⟩) s hs)

theorem exists_three (R : Finset (Q p)) (h : R.card ≤ 3) :
    ∃ t : Fin 3 → Q p, ∀ x ∈ R, ∃ i, x = t i := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact ⟨0, by simp⟩
  obtain ⟨s, u, hsu⟩ := exists_two (R.erase r) (by rw [card_erase_of_mem hr]; omega)
  refine ⟨![r, s, u], fun x hx => ?_⟩
  by_cases c : x = r
  · exact ⟨0, c⟩
  rcases hsu x (mem_erase.2 ⟨c, hx⟩) with e | e
  · exact ⟨1, e⟩
  · exact ⟨2, e⟩

section Count

variable {A B : Finset (Q p)} (hAB : ∀ x, Meets A x → x ∈ B)
include hAB

/-- A family of points that meet `A` and satisfy `P` embeds into `B.filter P`. -/
theorem card_family {ι : Type*} [Fintype ι] (f : ι → Q p) (hf : Function.Injective f)
    (P : Q p → Prop) [DecidablePred P] (hP : ∀ i, P (f i)) (hm : ∀ i, Meets A (f i)) :
    Fintype.card ι ≤ (B.filter P).card := by
  rw [← card_univ]
  exact card_le_card_of_injOn f (fun i _ => mem_filter.2 ⟨hAB _ (hm i), hP i⟩) hf.injOn

theorem one_rest (hp : 11 ≤ p) (b : ZMod 3) (h : (A.filter (fun x => ¬ x.1 = b)).card ≤ 1) :
    13 ≤ (B.filter (fun x => x.1 = b)).card := by
  classical
  have : NeZero p := ⟨by omega⟩
  obtain ⟨r, s, hrs⟩ := exists_two (A.filter (fun x => ¬ x.1 = b)) (by omega)
  have hr : ∃ r : Q p, ∀ x ∈ A, ¬ x.1 = b → x = r := by
    rcases (A.filter (fun x => ¬ x.1 = b)).eq_empty_or_nonempty with h0 | ⟨r, hr⟩
    · refine ⟨0, fun x hx c => ?_⟩
      have : x ∈ A.filter (fun x => ¬ x.1 = b) := mem_filter.2 ⟨hx, c⟩
      simp [h0] at this
    · exact ⟨r, fun x hx c => card_le_one.1 h x (mem_filter.2 ⟨hx, c⟩) r hr⟩
  obtain ⟨r, hr⟩ := hr
  have := card_family hAB (fun i : ZMod 7 × ZMod p => (b, r.2.1, i.1, i.2))
    (fun i j e => by simpa [Prod.ext_iff] using e) (fun x => x.1 = b) (fun _ => rfl) (by
      intro i x hx
      by_cases c : x.1 = b
      · exact Or.inl c.symm
      · exact Or.inr (Or.inl (by rw [hr x hx c])))
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
  omega

theorem two_rest (hp : 11 ≤ p) (b : ZMod 3) (h : (A.filter (fun x => ¬ x.1 = b)).card ≤ 2) :
    11 ≤ (B.filter (fun x => x.1 = b)).card := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨r, s, hrs⟩ := exists_two _ h
  have := card_family hAB (fun e : ZMod p => (b, r.2.1, s.2.2.1, e))
    (fun i j e => by simpa [Prod.ext_iff] using e) (fun x => x.1 = b) (fun _ => rfl) (by
      intro i x hx
      by_cases c : x.1 = b
      · exact Or.inl c.symm
      rcases hrs x (mem_filter.2 ⟨hx, c⟩) with e | e
      · exact Or.inr (Or.inl (by rw [e]))
      · exact Or.inr (Or.inr (Or.inl (by rw [e]))))
  rw [ZMod.card] at this
  omega

theorem three_rest (hp : 11 ≤ p) (b : ZMod 3) (h : (A.filter (fun x => ¬ x.1 = b)).card ≤ 3) :
    6 ≤ (B.filter (fun x => x.1 = b)).card := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨t, ht⟩ := exists_three _ h
  have cov : ∀ y : Q p, y.1 = b → (∀ i : Fin 3, y.2.1 = (t i).2.1 ∨ y.2.2.1 = (t i).2.2.1 ∨
      y.2.2.2 = (t i).2.2.2) → Meets A y := by
    intro y hy hi x hx
    by_cases c : x.1 = b
    · exact Or.inl (hy.trans c.symm)
    obtain ⟨i, e⟩ := ht x (mem_filter.2 ⟨hx, c⟩)
    rw [e]
    exact Or.inr (hi i)
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l, l = i ∨ l = j ∨ l = k := by decide
  by_cases h2 : ∃ i j, i ≠ j ∧ (t i).2.1 = (t j).2.1
  · obtain ⟨i, j, hij, e⟩ := h2
    obtain ⟨k, hk⟩ := third i j hij
    have := card_family hAB (fun z : ZMod p => (b, (t i).2.1, (t k).2.2.1, z))
      (fun i j e => by simpa [Prod.ext_iff] using e) (fun x => x.1 = b) (fun _ => rfl)
      (fun z => cov _ rfl fun l => by
        rcases hk l with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl e
        · exact Or.inr (Or.inl rfl))
    rw [ZMod.card] at this
    omega
  by_cases h3 : ∃ i j, i ≠ j ∧ (t i).2.2.1 = (t j).2.2.1
  · obtain ⟨i, j, hij, e⟩ := h3
    obtain ⟨k, hk⟩ := third i j hij
    have := card_family hAB (fun z : ZMod p => (b, (t k).2.1, (t i).2.2.1, z))
      (fun i j e => by simpa [Prod.ext_iff] using e) (fun x => x.1 = b) (fun _ => rfl)
      (fun z => cov _ rfl fun l => by
        rcases hk l with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl e)
        · exact Or.inl rfl)
    rw [ZMod.card] at this
    omega
  by_cases h4 : ∃ i j, i ≠ j ∧ (t i).2.2.2 = (t j).2.2.2
  · obtain ⟨i, j, hij, e⟩ := h4
    obtain ⟨k, hk⟩ := third i j hij
    have := card_family hAB (fun z : ZMod 7 => (b, (t k).2.1, z, (t i).2.2.2))
      (fun i j e => by simpa [Prod.ext_iff] using e) (fun x => x.1 = b) (fun _ => rfl)
      (fun z => cov _ rfl fun l => by
        rcases hk l with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr e)
        · exact Or.inl rfl)
    rw [ZMod.card] at this
    omega
  have i2 : Function.Injective fun i => (t i).2.1 := fun i j e =>
    by_contra fun c => h2 ⟨i, j, c, e⟩
  have i3 : Function.Injective fun i => (t i).2.2.1 := fun i j e =>
    by_contra fun c => h3 ⟨i, j, c, e⟩
  have := card_family hAB
    (fun σ : Equiv.Perm (Fin 3) => (b, (t (σ 0)).2.1, (t (σ 1)).2.2.1, (t (σ 2)).2.2.2))
    (fun σ τ e => by
      simp only [Prod.mk.injEq] at e
      have h0 := i2 e.2.1
      have h1 := i3 e.2.2.1
      have key : ∀ σ τ : Equiv.Perm (Fin 3), σ 0 = τ 0 → σ 1 = τ 1 → σ = τ := by decide
      exact key σ τ h0 h1)
    (fun x => x.1 = b) (fun _ => rfl)
    (fun σ => cov _ rfl fun l => by
      have key : ∀ σ : Equiv.Perm (Fin 3), ∀ l, l = σ 0 ∨ l = σ 1 ∨ l = σ 2 := by decide
      rcases key σ l with e | e | e <;> rw [e]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
  rw [show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide] at this
  exact this

theorem pair_two (hp : 11 ≤ p) (b : ZMod 3) (c : ZMod 5)
    (h : (A.filter (fun x => ¬ x.1 = b ∧ ¬ x.2.1 = c)).card ≤ 2) :
    2 ≤ (B.filter (fun x => x.1 = b ∧ x.2.1 = c)).card := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨r, s, hrs⟩ := exists_two _ h
  have cov : ∀ y : Q p, y.1 = b → y.2.1 = c → (y.2.2.1 = r.2.2.1 ∨ y.2.2.2 = r.2.2.2) →
      (y.2.2.1 = s.2.2.1 ∨ y.2.2.2 = s.2.2.2) → Meets A y := by
    intro y hb hc hr hs x hx
    by_cases cb : x.1 = b
    · exact Or.inl (hb.trans cb.symm)
    by_cases cc : x.2.1 = c
    · exact Or.inr (Or.inl (hc.trans cc.symm))
    rcases hrs x (mem_filter.2 ⟨hx, cb, cc⟩) with e | e
    · rw [e]; exact Or.inr (Or.inr hr)
    · rw [e]; exact Or.inr (Or.inr hs)
  by_cases h3 : r.2.2.1 = s.2.2.1
  · have := card_family hAB (fun z : ZMod p => (b, c, r.2.2.1, z))
      (fun i j e => by simpa [Prod.ext_iff] using e) (fun x => x.1 = b ∧ x.2.1 = c)
      (fun _ => ⟨rfl, rfl⟩) (fun z => cov _ rfl rfl (Or.inl rfl) (Or.inl h3))
    rw [ZMod.card] at this
    omega
  by_cases h4 : r.2.2.2 = s.2.2.2
  · have := card_family hAB (fun z : ZMod 7 => (b, c, z, r.2.2.2))
      (fun i j e => by simpa [Prod.ext_iff] using e) (fun x => x.1 = b ∧ x.2.1 = c)
      (fun _ => ⟨rfl, rfl⟩) (fun z => cov _ rfl rfl (Or.inr rfl) (Or.inr h4))
    rw [ZMod.card] at this
    omega
  have := card_family hAB
    (![(b, c, r.2.2.1, s.2.2.2), (b, c, s.2.2.1, r.2.2.2)] : Fin 2 → Q p)
    (fun i j e => by
      fin_cases i <;> fin_cases j <;> simp [Prod.ext_iff, h3, Ne.symm h3] at e ⊢)
    (fun x => x.1 = b ∧ x.2.1 = c) (fun i => by fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun i => by
      fin_cases i
      · exact cov _ rfl rfl (Or.inl rfl) (Or.inr rfl)
      · exact cov _ rfl rfl (Or.inr rfl) (Or.inl rfl))
  simpa using this

theorem pair_none (hp : 11 ≤ p) (b : ZMod 3) (c : ZMod 5)
    (h : ∀ x ∈ A, ¬ x.1 = b → x.2.1 = c) : 13 ≤ B.card := by
  have : NeZero p := ⟨by omega⟩
  have := card_family hAB (fun i : ZMod 7 × ZMod p => (b, c, i.1, i.2))
    (fun i j e => by simpa [Prod.ext_iff] using e) (fun _ => True) (fun _ => trivial) (by
      intro i x hx
      by_cases cb : x.1 = b
      · exact Or.inl cb.symm
      · exact Or.inr (Or.inl (h x hx cb).symm))
  rw [Fintype.card_prod, ZMod.card, ZMod.card, filter_true] at this
  omega

end Count

theorem fiber_split (A : Finset (Q p)) (b : ZMod 3) :
    (A.filter (fun x => x.1 = b)).card + (A.filter (fun x => ¬ x.1 = b)).card = A.card :=
  card_filter_add_card_filter_not _

theorem fiber_total (A : Finset (Q p)) : A.card = (A.filter (fun x => x.1 = 0)).card
    + (A.filter (fun x => x.1 = 1)).card + (A.filter (fun x => x.1 = 2)).card := by
  have := card_eq_sum_card_fiberwise (s := A) (t := (univ : Finset (ZMod 3))) (f := fun x => x.1)
    (fun _ _ => mem_univ _)
  rw [this]
  exact Fin.sum_univ_three (fun a => (A.filter (fun x => x.1 = (show ZMod 3 from a))).card)

theorem thirteen (hp : 11 ≤ p) (A B : Finset (Q p)) (hAB : ∀ x, Meets A x → x ∈ B)
    (hBA : ∀ x, Meets B x → x ∈ A) (hle : A.card ≤ B.card) : 13 ≤ A.card + B.card := by
  by_contra hc
  have sub : ∀ (S : Finset (Q p)) (P : Q p → Prop) [DecidablePred P], (S.filter P).card ≤ S.card :=
    fun S P _ => card_filter_le S P
  have tA := fiber_total A
  have tB := fiber_total B
  have z3 : ∀ b : ZMod 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  have big : ∀ n, n ≤ 3 → n * 1 ≤ A.card → ∃ b : ZMod 3,
      (A.card + 2) / 3 ≤ (A.filter (fun x => x.1 = b)).card := by
    intro _ _ _
    by_contra h
    simp only [not_exists, not_le] at h
    have := h 0
    have := h 1
    have := h 2
    omega
  obtain ⟨b0, hb0⟩ := big 0 (by omega) (by omega)
  have s0 := fiber_split A b0
  rcases (show A.card ≤ 1 ∨ (2 ≤ A.card ∧ A.card ≤ 4) ∨ A.card = 5 ∨
      (A.card = 6 ∧ B.card = 6) by omega) with h | ⟨h, h'⟩ | h | ⟨hA, hB⟩
  · have := one_rest hAB hp b0 (by omega)
    have := sub B (fun x => x.1 = b0)
    omega
  · have := two_rest hAB hp b0 (by omega)
    have := sub B (fun x => x.1 = b0)
    omega
  · have h6 := three_rest hAB hp b0 (by omega)
    have := fiber_split B b0
    have := one_rest hBA hp b0 (by omega)
    have := sub A (fun x => x.1 = b0)
    omega
  have small : ∀ (X Y : Finset (Q p)), (∀ x, Meets X x → x ∈ Y) → (∀ x, Meets Y x → x ∈ X) →
      X.card = 6 → Y.card = 6 → ∀ b : ZMod 3, (X.filter (fun x => x.1 = b)).card ≤ 2 := by
    intro X Y h1 h2 hX hY b
    by_contra c
    have := fiber_split X b
    have := three_rest h1 hp b (by omega)
    have := fiber_split Y b
    have := one_rest h2 hp b (by omega)
    have := sub X (fun x => x.1 = b)
    omega
  have two : ∀ (X : Finset (Q p)), X.card = 6 →
      (∀ b : ZMod 3, (X.filter (fun x => x.1 = b)).card ≤ 2) →
      ∀ b : ZMod 3, (X.filter (fun x => x.1 = b)).card = 2 := by
    intro X hX h b
    have := fiber_total X
    have := h 0
    have := h 1
    have := h 2
    rcases z3 b with rfl | rfl | rfl <;> omega
  have eA := two A hA (small A B hAB hBA hA hB)
  have eB := two B hB (small B A hBA hAB hB hA)
  have : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ u.2.1 = v.2.1 :=
    exists_ne_map_eq_of_card_lt_of_maps_to (t := (univ : Finset (ZMod 5)))
      (by rw [card_univ, ZMod.card]; omega) (fun _ _ => mem_univ _)
  obtain ⟨u, hu, v, hv, huv, e⟩ := this
  have third : ∀ s t : ZMod 3, ∃ b, s ≠ b ∧ t ≠ b := by decide
  obtain ⟨b, hub, hvb⟩ := third u.1 v.1
  set c := u.2.1 with hc'
  have rest4 : ∀ (X : Finset (Q p)), X.card = 6 →
      (∀ b : ZMod 3, (X.filter (fun x => x.1 = b)).card = 2) →
      ∀ b : ZMod 3, (X.filter (fun x => ¬ x.1 = b)).card = 4 := by
    intro X hX h b
    have := fiber_split X b
    have := h b
    omega
  have le2 : ∀ (X : Finset (Q p)) (b : ZMod 3), (X.filter (fun x => ¬ x.1 = b)).card = 4 →
      ∀ u v : Q p, u ∈ X → v ∈ X → u ≠ v → ¬ u.1 = b → ¬ v.1 = b → u.2.1 = c → v.2.1 = c →
      (X.filter (fun x => ¬ x.1 = b ∧ ¬ x.2.1 = c)).card ≤ 2 := by
    intro X b h4 u v hu hv huv hub hvb huc hvc
    have hsub : X.filter (fun x => ¬ x.1 = b ∧ ¬ x.2.1 = c) ⊆
        ((X.filter (fun x => ¬ x.1 = b)).erase u).erase v := by
      intro x hx
      obtain ⟨hx, hb, hc⟩ := mem_filter.1 hx
      exact mem_erase.2 ⟨fun h => hc (h ▸ hvc), mem_erase.2 ⟨fun h => hc (h ▸ huc),
        mem_filter.2 ⟨hx, hb⟩⟩⟩
    have m1 : u ∈ X.filter (fun x => ¬ x.1 = b) := mem_filter.2 ⟨hu, hub⟩
    have m2 : v ∈ (X.filter (fun x => ¬ x.1 = b)).erase u :=
      mem_erase.2 ⟨huv.symm, mem_filter.2 ⟨hv, hvb⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem m2, card_erase_of_mem m1, h4] at this
    exact this
  have hB2 := pair_two hAB hp b c (le2 A b (rest4 A hA eA b) u v hu hv huv hub hvb rfl e.symm)
  have allB : B.filter (fun x => x.1 = b ∧ x.2.1 = c) = B.filter (fun x => x.1 = b) :=
    eq_of_subset_of_card_le (fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.1⟩)
      (by rw [eB b]; exact hB2)
  obtain ⟨y, z, hyz, hs⟩ := card_eq_two.1 (eB b)
  have my : y ∈ B.filter (fun x => x.1 = b ∧ x.2.1 = c) := by rw [allB, hs]; simp
  have mz : z ∈ B.filter (fun x => x.1 = b ∧ x.2.1 = c) := by rw [allB, hs]; simp
  obtain ⟨hy, hyb, hyc⟩ := mem_filter.1 my
  obtain ⟨hz, hzb, hzc⟩ := mem_filter.1 mz
  have fill : ∀ b' : ZMod 3, b' ≠ b → ∀ x ∈ A, x.1 = b' → x.2.1 = c := by
    intro b' hb' x hx hxb
    have h2 := pair_two hBA hp b' c (le2 B b' (rest4 B hB eB b') y z hy hz hyz
      (by rw [hyb]; exact hb'.symm) (by rw [hzb]; exact hb'.symm) hyc hzc)
    have all : A.filter (fun x => x.1 = b' ∧ x.2.1 = c) = A.filter (fun x => x.1 = b') :=
      eq_of_subset_of_card_le
        (fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.1⟩)
        (by rw [eA b']; exact h2)
    have : x ∈ A.filter (fun x => x.1 = b' ∧ x.2.1 = c) := by
      rw [all]; exact mem_filter.2 ⟨hx, hxb⟩
    exact (mem_filter.1 this).2.2
  have := pair_none hAB hp b c (fun x hx h => fill x.1 h x hx rfl)
  omega

/-- The odd coordinates of a vertex. -/
def odd' (x : P p) : Q p := (x.1.1.1.2, x.1.1.2, x.1.2, x.2)

theorem thirteen_le (hp : 11 ≤ p) (D : Finset (P p)) (hD : IsDom (D : Set (P p))) :
    13 ≤ D.card := by
  classical
  have : NeZero p := ⟨by omega⟩
  let A : Finset (Q p) := (D.filter (fun d => d.1.1.1.1 = 0)).image odd'
  let B : Finset (Q p) := (D.filter (fun d => ¬ d.1.1.1.1 = 0)).image (fun d => -odd' d)
  have mk : ∀ (a : ZMod 2) (y : Q p), ∃ v : P p, v.1.1.1.1 = a ∧ odd' v = y :=
    fun a y => ⟨((((a, y.1), y.2.1), y.2.2.1), y.2.2.2), rfl, rfl⟩
  have z2 : ∀ a : ZMod 2, ¬ a = 0 → a = 1 := by decide
  have adj : ∀ v d : P p, (unitGraph (P p)).Adj v d → v.1.1.1.1 + d.1.1.1.1 ≠ 0 ∧
      ∀ s : Q p, s = -odd' d → ¬ (odd' v).1 = s.1 ∧ ¬ (odd' v).2.1 = s.2.1 ∧
        ¬ (odd' v).2.2.1 = s.2.2.1 ∧ ¬ (odd' v).2.2.2 = s.2.2.2 := by
    intro v d h
    obtain ⟨h1, h2, h3, h4, h5⟩ := (isUnit_P _).1 h.2
    refine ⟨h1, fun s hs => ?_⟩
    subst hs
    exact ⟨fun e => h2 (add_eq_zero_iff_eq_neg.2 e), fun e => h3 (add_eq_zero_iff_eq_neg.2 e),
      fun e => h4 (add_eq_zero_iff_eq_neg.2 e), fun e => h5 (add_eq_zero_iff_eq_neg.2 e)⟩
  have hAB : ∀ x, Meets A x → x ∈ B := by
    intro x hx
    by_contra c
    obtain ⟨v, v1, v2⟩ := mk 1 (-x)
    have hv : v ∉ (D : Set (P p)) := fun h => c (mem_image.2
      ⟨v, mem_filter.2 ⟨h, by rw [v1]; decide⟩, by rw [v2, neg_neg]⟩)
    obtain ⟨d, hd, ha⟩ := hD v hv
    obtain ⟨h1, h2, h3, h4, h5⟩ := (isUnit_P _).1 ha.2
    have d0 : d.1.1.1.1 = 0 := by
      have key : ∀ s : ZMod 2, 1 + s ≠ 0 → s = 0 := by decide
      exact key _ (by rw [← v1]; exact h1)
    have hm := hx (odd' d) (mem_image.2 ⟨d, mem_filter.2 ⟨hd, d0⟩, rfl⟩)
    have e : odd' v + odd' d = -x + odd' d := by rw [v2]
    simp only [odd', Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at e hm
    rcases hm with m | m | m | m
    · exact h2 (by change v.1.1.1.2 + d.1.1.1.2 = 0; rw [e.1, m, neg_add_cancel])
    · exact h3 (by change v.1.1.2 + d.1.1.2 = 0; rw [e.2.1, m, neg_add_cancel])
    · exact h4 (by change v.1.2 + d.1.2 = 0; rw [e.2.2.1, m, neg_add_cancel])
    · exact h5 (by change v.2 + d.2 = 0; rw [e.2.2.2, m, neg_add_cancel])
  have hBA : ∀ x, Meets B x → x ∈ A := by
    intro x hx
    by_contra c
    obtain ⟨v, v1, v2⟩ := mk 0 x
    have hv : v ∉ (D : Set (P p)) := fun h => c (mem_image.2 ⟨v, mem_filter.2 ⟨h, v1⟩, v2⟩)
    obtain ⟨d, hd, ha⟩ := hD v hv
    obtain ⟨h1, h2⟩ := adj v d ha
    have d1 : ¬ d.1.1.1.1 = 0 := by rw [v1, zero_add] at h1; exact h1
    have hm := hx (-odd' d) (mem_image.2 ⟨d, mem_filter.2 ⟨hd, d1⟩, rfl⟩)
    have := h2 _ rfl
    rw [v2] at this
    rcases hm with m | m | m | m
    exacts [this.1 m, this.2.1 m, this.2.2.1 m, this.2.2.2 m]
  have cards : A.card + B.card ≤ D.card := by
    have := card_filter_add_card_filter_not (s := D) (fun d => d.1.1.1.1 = 0)
    have : A.card ≤ (D.filter (fun d => d.1.1.1.1 = 0)).card := card_image_le
    have : B.card ≤ (D.filter (fun d => ¬ d.1.1.1.1 = 0)).card := card_image_le
    omega
  rcases le_total A.card B.card with h | h
  · exact (thirteen hp A B hAB hBA h).trans cards
  · have := thirteen hp B A hBA hAB h
    omega

theorem domNum_P_eq (hp : 11 ≤ p) : domNum (P p) = 13 := by
  have : NeZero p := ⟨by omega⟩
  refine le_antisymm (domNum_P hp) (le_csInf ?_ ?_)
  · exact ⟨_, _, isDom_E13 hp, rfl⟩
  rintro c ⟨D, hD, rfl⟩
  have hf : IsDom (D.toFinite.toFinset : Set (P p)) := by rwa [Set.Finite.coe_toFinset]
  calc (13 : Cardinal) ≤ (D.toFinite.toFinset.card : Cardinal) := by
        exact_mod_cast thirteen_le hp _ hf
    _ = Cardinal.mk (D.toFinite.toFinset : Set (P p)) := by rw [← Cardinal.mk_coe_finset]; rfl
    _ = Cardinal.mk D := by rw [Set.Finite.coe_toFinset]

/-- For every prime `p ≥ 11` the unit graph of `ZMod (2 * 3 * 5 * 7 * p)` has domination number
`13` and total domination number `14`. -/
theorem domNum_and_totalDomNum (hp : 11 ≤ p) :
    domNum (ZMod (2 * 3 * 5 * 7 * p)) = 13 ∧ totalDomNum (ZMod (2 * 3 * 5 * 7 * p)) = 14 :=
  ⟨(domNum_congr (crt hp)).trans (domNum_P_eq hp), (domNum_le_and_totalDomNum hp).2⟩

end UnitDom
