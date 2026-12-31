import Proofs.ZdgMat4

/-!
# The remaining cases, the transfer to matrices and the extremal family
-/

namespace ZdgMat4

open Matrix Finset Module Submodule ZdgInc
open scoped Classical

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F]

local notation "V" => (Fin 4 → F)
local notation "W" => Submodule F (Fin 4 → F)
local notation "d" => Module.finrank F
local notation "q" => Fintype.card F

theorem le_of_points {A B : W} (h : ∀ r : W, d r = 1 → r ≤ A → r ≤ B) : A ≤ B := by
  intro v hv
  by_cases h0 : v = 0
  · rw [h0]
    exact zero_mem B
  exact h (span F {v}) (finrank_span_singleton h0) ((span_singleton_le_iff_mem _ _).2 hv)
    (mem_span_singleton_self v)

theorem le_of_planes {a p : W} (h : ∀ J : W, d J = 3 → p ≤ J → a ≤ J) : a ≤ p := by
  intro v hv
  by_contra hp
  obtain ⟨f, hfv, hfp⟩ := exists_dual_map_eq_bot_of_notMem hp inferInstance
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [finrank_fin_fun] at h1
  have h2 : d (LinearMap.range f) ≤ 1 := by
    have := finrank_le (LinearMap.range f)
    rwa [finrank_self] at this
  have h3 : LinearMap.range f ≠ ⊥ := fun e =>
    hfv (by rw [LinearMap.range_eq_bot.1 e]; rfl)
  have h4 : d (LinearMap.range f) ≠ 0 := fun e => h3 (finrank_eq_zero.1 e)
  have h5 : p ≤ LinearMap.ker f := fun x hx => by
    have : f x ∈ p.map f := mem_map_of_mem hx
    rwa [hfp, mem_bot] at this
  exact hfv (h _ (by omega) h5 hv)

theorem ptS {p H : W} (h1 : p ≤ H) (h2 : d p = 1) : Pt ⊥ H p := ⟨bot_le, h1, by rw [finrank_bot, h2]⟩

theorem lnS {l H : W} (h1 : l ≤ H) (h2 : d l = 2) : Ln ⊥ H l := ⟨bot_le, h1, by rw [finrank_bot, h2]⟩

theorem ptQ {p x : W} (hp : d p = 1) (h1 : p ≤ x) (h2 : d x = 2) : Pt p ⊤ x :=
  ⟨h1, le_top, by rw [hp, h2]⟩

theorem lnQ {p x : W} (hp : d p = 1) (h1 : p ≤ x) (h2 : d x = 3) : Ln p ⊤ x :=
  ⟨h1, le_top, by rw [hp, h2]⟩

theorem secS {H : W} (h : d H = 3) : d H = d (⊥ : W) + 3 := by rw [finrank_bot, h]

theorem secQ {p : W} (h : d p = 1) : d (⊤ : W) = d p + 3 := by
  rw [finrank_top, finrank_fin_fun, h]

theorem tri {T : Finset (W × W)} (h3 : T.card = 3) (ne : ∀ x ∈ T, x.1 ≠ x.2)
    (adj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x.1 = y.2 ∨ y.1 = x.2) {z : W × W} (hz : z ∈ T) :
    ∃ a ∈ T, ∃ b ∈ T, a.1 = z.2 ∧ b.2 = z.1 ∧ b.1 = a.2 := by
  have E := edges T (fun x => x.1) (fun x => x.2) ne adj
  have h2 : (T.erase z).card = 2 := by rw [card_erase_of_mem hz]; omega
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 h2
  have hx : x ∈ T ∧ x ≠ z := by
    have : x ∈ T.erase z := by rw [he]; exact mem_insert_self _ _
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  have hy : y ∈ T ∧ y ≠ z := by
    have : y ∈ T.erase z := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  have fin : ∀ a ∈ T, ∀ b ∈ T, a ≠ z → b ≠ z → a ≠ b → a.1 = z.2 → z.1 = b.2 →
      ∃ a ∈ T, ∃ b ∈ T, a.1 = z.2 ∧ b.2 = z.1 ∧ b.1 = a.2 := by
    intro a ha b hb _ _ hab e1 e2
    refine ⟨a, ha, b, hb, e1, e2.symm, ?_⟩
    rcases adj a ha b hb hab with h | h
    · exact absurd (e2.trans (h.symm.trans e1)) (ne z hz)
    · exact h
  rcases adj z hz x hx.1 (Ne.symm hx.2) with a | a <;>
    rcases adj z hz y hy.1 (Ne.symm hy.2) with b | b
  · exact absurd (E.2.2 x hx.1 y hy.1 (a.symm.trans b)) hxy
  · exact fin y hy.1 x hx.1 hy.2 hx.2 (Ne.symm hxy) b a
  · exact fin x hx.1 y hy.1 hx.2 hy.2 hxy a b
  · exact absurd (E.2.1 x hx.1 y hy.1 (a.trans b.symm)) hxy

theorem clos_pt {M : Finset (W × W)} (hM : IsCl M)
    (hmax : ∀ r, Valid r → (∀ y ∈ M, y ≠ r → Adj r y) → r ∈ M) : ∀ p p' r H : W, (p, H) ∈ M → (p', H) ∈ M → p ≤ H → p' ≤ H → d r = 1 →
      d H = 3 → r ≤ p ⊔ p' → (r, H) ∈ M := by
    intro p p' r H h h' hp hp' dr dH hr
    refine hmax (r, H) ⟨by show d r + d H = 4; omega, by show 1 ≤ d r; omega,
      by show d r ≤ 3; omega⟩ fun y hy _ => ?_
    by_cases c : y.1 ≤ H
    · exact .inr c
    have a : p ≤ y.2 := by
      rcases hM.2 (p, H) h y hy (fun e => c (by rw [← e]; exact hp)) with k | k
      · exact k
      · exact absurd k c
    have b : p' ≤ y.2 := by
      rcases hM.2 (p', H) h' y hy (fun e => c (by rw [← e]; exact hp')) with k | k
      · exact k
      · exact absurd k c
    exact .inl (hr.trans (sup_le a b))
theorem clos_pl {M : Finset (W × W)} (hM : IsCl M)
    (hmax : ∀ r, Valid r → (∀ y ∈ M, y ≠ r → Adj r y) → r ∈ M) : ∀ p H H' K : W, (p, H) ∈ M → (p, H') ∈ M → p ≤ H → p ≤ H' → d p = 1 →
      d K = 3 → H ⊓ H' ≤ K → (p, K) ∈ M := by
    intro p H H' K h h' hp hp' dp dK hK
    refine hmax (p, K) ⟨by show d p + d K = 4; omega, by show 1 ≤ d p; omega,
      by show d p ≤ 3; omega⟩ fun y hy _ => ?_
    by_cases c : p ≤ y.2
    · exact .inl c
    have a : y.1 ≤ H := by
      rcases hM.2 (p, H) h y hy (fun e => c (by rw [← e]; exact hp)) with k | k
      · exact absurd k c
      · exact k
    have b : y.1 ≤ H' := by
      rcases hM.2 (p, H') h' y hy (fun e => c (by rw [← e]; exact hp')) with k | k
      · exact absurd k c
      · exact k
    exact .inr ((le_inf a b).trans hK)
set_option maxHeartbeats 1000000 in
theorem caseFull {M T1 T2 : Finset (W × W)} (hM : IsCl M) (m1 : ∀ x ∈ T1, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3)
    (m2 : ∀ x ∈ T2, x ∈ M ∧ d x.1 = 2 ∧ d x.2 = 2 ∧ x.1 ≠ x.2) (z3 : T2.card ≤ 3)
    (full : ∃ H0 : W, d H0 = 3 ∧ ∀ p : W, d p = 1 → p ≤ H0 → (p, H0) ∈ M) :
    T1.card + T2.card ≤ 3 * q ^ 2 + 2 * q + 6 := by
  have hq := two_le (F := F)
  have hqq : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
  have adjT : ∀ x ∈ T1, ∀ p H : W, (p, H) ∈ M → x ≠ (p, H) → x.1 ≤ H ∨ p ≤ x.2 :=
    fun x hx p H h ne => hM.2 x (m1 x hx).1 (p, H) h ne
  have memM : ∀ x : W × W, ∀ H : W, x ∈ M → x.2 = H → (x.1, H) ∈ M := by
    intro x H hx e
    rw [← e]
    exact hx
  have zadj : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → x.1 = y.2 ∨ y.1 = x.2 := by
    intro x hx y hy hne
    have a := m2 x hx
    have b := m2 y hy
    rcases hM.2 x a.1 y b.1 hne with h | h
    · exact .inl (eqf h (by rw [a.2.1, b.2.2.1]))
    · exact .inr (eqf h (by rw [b.2.1, a.2.2.1]))
  have zne : ∀ x ∈ T2, x.1 ≠ x.2 := fun x hx => (m2 x hx).2.2.2
  have Ez := edges T2 (fun x => x.1) (fun x => x.2) zne zadj
  obtain ⟨H0, dH, hf⟩ := full
  have hin : ∀ x ∈ T1, x.2 ≠ H0 → x.1 ≤ H0 := by
    intro x hx hne
    by_contra hc
    have : H0 ≤ x.2 := le_of_points fun r dr hr => by
      rcases adjT x hx r H0 (hf r dr hr) (fun e => hne (by rw [e])) with k | k
      · exact absurd k hc
      · exact k
    exact hne (eqf this (by rw [dH, (m1 x hx).2.2])).symm
  have hz : ∀ z ∈ T2, z.1 ≤ H0 := by
    intro z hz
    by_contra hc
    have : H0 ≤ z.2 := le_of_points fun r dr hr => by
      have ne : z ≠ (r, H0) := fun e => by
        have h1 := (m2 z hz).2.1
        rw [e] at h1
        change d r = 2 at h1
        omega
      rcases hM.2 z (m2 z hz).1 (r, H0) (hf r dr hr) ne with k | k
      · exact absurd k hc
      · exact k
    have := finrank_mono (R := F) this
    have := (m2 z hz).2.2.1
    omega
  set G := T1.filter fun x => x.2 = H0 ∧ x.1 ≤ x.2 with hG
  set F' := T1.filter fun x => x.2 ≠ H0 ∧ x.1 ≤ x.2 with hF'
  set N1 := T1.filter fun x => x.2 ≠ H0 ∧ ¬x.1 ≤ x.2 with hN1
  set N2 := T1.filter fun x => x.2 = H0 ∧ ¬x.1 ≤ x.2 with hN2
  have cT : T1.card ≤ G.card + F'.card + N1.card + N2.card := by
    have sub : T1 ⊆ G ∪ F' ∪ N1 ∪ N2 := by
      intro x hx
      by_cases a : x.2 = H0 <;> by_cases b : x.1 ≤ x.2
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, a, b⟩)))
      · exact mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩))
    have h1 := card_le_card sub
    have h2 := card_union_le (G ∪ F' ∪ N1) N2
    have h3 := card_union_le (G ∪ F') N1
    have h4 := card_union_le G F'
    omega
  have mF : ∀ x ∈ F', x ∈ T1 ∧ x.2 ≠ H0 ∧ x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
  have mN : ∀ x ∈ N1, x ∈ T1 ∧ x.2 ≠ H0 ∧ ¬x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
  have cG : G.card ≤ q ^ 2 + q + 1 := by
    have same : ∀ x ∈ G, ∀ y ∈ G, x.2 = y.2 := fun x hx y hy => by
      rw [(mem_filter.1 hx).2.1, (mem_filter.1 hy).2.1]
    rw [← card_fst G same]
    refine mid3 (bot_le : ⊥ ≤ H0) (by rw [finrank_bot, dH]) _ fun C hC => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    rw [hG, mem_filter] at hx
    exact ⟨bot_le, hx.2.1 ▸ hx.2.2, by rw [finrank_bot, (m1 x hx.1).2.1]⟩
  have cN2 : N2.card ≤ 1 := card_le_one.2 fun x hx y hy => by
    rw [hN2, mem_filter] at hx hy
    by_contra hne
    rcases hM.2 x (m1 x hx.1).1 y (m1 y hy.1).1 hne with h | h
    · exact hx.2.2 (by rw [hx.2.1, ← hy.2.1]; exact h)
    · exact hy.2.2 (by rw [hy.2.1, ← hx.2.1]; exact h)
  set φ : W × W → W × W := fun x => (x.1, x.2 ⊓ H0) with hφ
  have dm : ∀ x ∈ T1, x.2 ≠ H0 → d (x.2 ⊓ H0 : W) = 2 := fun x hx h =>
    inf_planes (m1 x hx).2.2 dH h
  have cF : F'.card ≤ q * (F'.image φ).card := by
    refine card_le_mul_card_image F' q fun a ha => ?_
    obtain ⟨x0, hx0, e0⟩ := mem_image.1 ha
    have same : ∀ x ∈ F'.filter (fun x => φ x = a), ∀ y ∈ F'.filter (fun x => φ x = a),
        x.1 = y.1 := fun x hx y hy =>
      (congrArg Prod.fst (mem_filter.1 hx).2).trans (congrArg Prod.fst (mem_filter.1 hy).2).symm
    rw [← card_snd _ same]
    have b := mF x0 hx0
    have ea : x0.2 ⊓ H0 = a.2 := (congrArg Prod.snd e0 :)
    refine planes2' (m := a.2) (H := H0) (by rw [← ea]; exact dm x0 b.1 b.2.1) dH
      (by rw [← ea]; exact inf_le_right) _ fun K hK => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hK
    rw [mem_filter] at hx
    have c := mF x hx.1
    have ex : x.2 ⊓ H0 = a.2 := (congrArg Prod.snd hx.2 :)
    exact ⟨(m1 x c.1).2.2, by rw [← ex]; exact inf_le_left, c.2.1⟩
  have injN : ∀ x ∈ N1, ∀ y ∈ N1, φ x = φ y → x = y := by
    intro x hx y hy e
    have a := mN x hx
    have b := mN y hy
    have e1 : x.1 = y.1 := (congrArg Prod.fst e :)
    have e2 : x.2 ⊓ H0 = y.2 ⊓ H0 := (congrArg Prod.snd e :)
    by_contra hne
    rcases hM.2 x (m1 x a.1).1 y (m1 y b.1).1 hne with h | h
    · have : x.1 ≤ y.2 ⊓ H0 := le_inf h (hin x a.1 a.2.1)
      exact a.2.2 ((this.trans e2.ge).trans inf_le_left)
    · have : y.1 ≤ x.2 ⊓ H0 := le_inf h (hin y b.1 b.2.1)
      exact b.2.2 ((this.trans e2.le).trans inf_le_left)
  have cN : (N1.image φ).card = N1.card := card_image_of_injOn fun x hx y hy => injN x hx y hy
  set F0 := F'.image φ with hF0
  set N0 := N1.image φ with hN0
  have mF0 : ∀ u ∈ F0, ∃ x ∈ F', φ x = u := fun u hu => mem_image.1 hu
  have mN0 : ∀ u ∈ N0, ∃ x ∈ N1, φ x = u := fun u hu => mem_image.1 hu
  have pre : ∀ u ∈ F0 ∪ N0, ∃ x ∈ T1, x.2 ≠ H0 ∧ φ x = u := by
    intro u hu
    rcases mem_union.1 hu with h | h
    · obtain ⟨x, hx, e⟩ := mF0 u h
      exact ⟨x, (mF x hx).1, (mF x hx).2.1, e⟩
    · obtain ⟨x, hx, e⟩ := mN0 u h
      exact ⟨x, (mN x hx).1, (mN x hx).2.1, e⟩
  have uF : ∀ u ∈ F0, Inc ⊥ H0 u.1 u.2 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mF0 u hu
    have a := mF x hx
    have i := hin x a.1 a.2.1
    exact ⟨ptS i (m1 x a.1).2.1, lnS inf_le_right (dm x a.1 a.2.1), le_inf a.2.2 i⟩
  have uN : ∀ u ∈ N0, Pt ⊥ H0 u.1 ∧ Ln ⊥ H0 u.2 ∧ ¬u.1 ≤ u.2 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mN0 u hu
    have a := mN x hx
    have i := hin x a.1 a.2.1
    exact ⟨ptS i (m1 x a.1).2.1, lnS inf_le_right (dm x a.1 a.2.1),
      fun h => a.2.2 (h.trans inf_le_left)⟩
  have uadj : ∀ u ∈ F0 ∪ N0, ∀ v ∈ F0 ∪ N0, u ≠ v → u.1 ≤ v.2 ∨ v.1 ≤ u.2 := by
    intro u hu v hv huv
    obtain ⟨x, hx, hx2, rfl⟩ := pre u hu
    obtain ⟨y, hy, hy2, rfl⟩ := pre v hv
    rcases hM.2 x (m1 x hx).1 y (m1 y hy).1 (fun e => huv (e ▸ rfl)) with h | h
    · exact .inl (le_inf h (hin x hx hx2))
    · exact .inr (le_inf h (hin y hy hy2))
  have B := inPlane (secS dH) id F0 N0 uF uN Function.injective_id.injOn
    Function.injective_id.injOn uadj q (by omega)
  have qF : q * F0.card ≤ q * (2 * q + 1) := Nat.mul_le_mul_left _ B.1
  rcases Nat.lt_or_ge T2.card 2 with t | t
  · have := B.2
    linarith
  have pairN : ∀ z ∈ T2, ∀ z' ∈ T2, z'.1 = z.2 → N1.card ≤ 2 := by
    intro z hz2 z' hz' e
    have a := m2 z hz2
    have b := m2 z' hz'
    have sub : N1 ⊆ (N1.filter fun x => x.2 ⊓ H0 = z.1) ∪
        (N1.filter fun x => x.1 ≤ z.2 ⊓ z'.2) := by
      intro x hx
      have c := mN x hx
      by_cases h1 : x.2 ⊓ H0 = z.1
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h1⟩)
      refine mem_union_right _ (mem_filter.2 ⟨hx, ?_⟩)
      have dx := (m1 x c.1).2.1
      have nz : ∀ w ∈ T2, x ≠ w := fun w hw h => by
        have h2 := (m2 w hw).2.1
        rw [← h] at h2
        omega
      have k1 : x.1 ≤ z.2 := by
        rcases hM.2 x (m1 x c.1).1 z a.1 (nz z hz2) with h | h
        · exact h
        exact absurd (eqf (le_inf h (hz z hz2)) (by rw [dm x c.1 c.2.1, a.2.1])).symm h1
      refine le_inf k1 ?_
      rcases hM.2 x (m1 x c.1).1 z' b.1 (nz z' hz') with h | h
      · exact h
      have : z.2 = x.2 ⊓ H0 := eqf (le_inf (e ▸ h) (e ▸ hz z' hz'))
        (by rw [dm x c.1 c.2.1, a.2.2.1])
      exact absurd (k1.trans (this.le.trans inf_le_left)) c.2.2
    have c1 : (N1.filter fun x => x.2 ⊓ H0 = z.1).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      rw [mem_filter] at hx hy
      have ax := mN x hx.1
      have ay := mN y hy.1
      by_contra hne
      have e2 : x.2 ⊓ H0 = y.2 ⊓ H0 := hx.2.trans hy.2.symm
      rcases hM.2 x (m1 x ax.1).1 y (m1 y ay.1).1 hne with h | h
      · have : x.1 ≤ y.2 ⊓ H0 := le_inf h (hin x ax.1 ax.2.1)
        exact ax.2.2 ((this.trans e2.ge).trans inf_le_left)
      · have : y.1 ≤ x.2 ⊓ H0 := le_inf h (hin y ay.1 ay.2.1)
        exact ay.2.2 ((this.trans e2.le).trans inf_le_left)
    have c2 : (N1.filter fun x => x.1 ≤ z.2 ⊓ z'.2).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      rw [mem_filter] at hx hy
      have ax := mN x hx.1
      have ay := mN y hy.1
      have ne : z.2 ≠ z'.2 := fun h => b.2.2.2 (e.trans h)
      have dz : d (z.2 ⊓ z'.2 : W) ≤ 1 := by
        have : d (z.2 ⊓ z'.2 : W) < d z.2 := dlt inf_le_left fun c =>
          ne (eqf (le_trans c inf_le_right) (by rw [a.2.2.1, b.2.2.1]))
        have := a.2.2.1
        omega
      have ex := eqf hx.2 (by rw [(m1 x ax.1).2.1]; exact dz)
      have ey := eqf hy.2 (by rw [(m1 y ay.1).2.1]; exact dz)
      have exy : x.1 = y.1 := ex.trans ey.symm
      by_contra hne
      rcases hM.2 x (m1 x ax.1).1 y (m1 y ay.1).1 hne with h | h
      · exact ay.2.2 (exy ▸ h)
      · exact ax.2.2 (exy.symm ▸ h)
    have h1 := card_le_card sub
    have h2 := card_union_le (N1.filter fun x => x.2 ⊓ H0 = z.1)
      (N1.filter fun x => x.1 ≤ z.2 ⊓ z'.2)
    omega
  rcases Nat.lt_or_ge T2.card 3 with t3 | t3
  · have e2 : T2.card = 2 := by omega
    obtain ⟨z, z', hne, he⟩ := card_eq_two.1 e2
    have hz1 : z ∈ T2 := by rw [he]; exact mem_insert_self _ _
    have hz2 : z' ∈ T2 := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    have n2 : N1.card ≤ 2 := by
      rcases zadj z hz1 z' hz2 hne with h | h
      · exact pairN z' hz2 z hz1 h
      · exact pairN z hz1 z' hz2 h
    linarith
  have e3 : T2.card = 3 := by omega
  obtain ⟨z, hz0⟩ := card_pos.1 (show 0 < T2.card by omega)
  obtain ⟨z', hz', z'', hz'', e1, e2, e3'⟩ := tri e3 zne zadj hz0
  obtain ⟨L1, h1⟩ : ∃ L, z.1 = L := ⟨_, rfl⟩
  obtain ⟨L2, h2⟩ : ∃ L, z.2 = L := ⟨_, rfl⟩
  obtain ⟨L3, h3⟩ : ∃ L, z'.2 = L := ⟨_, rfl⟩
  have t1 : (L1, L2) ∈ T2 := by rw [← h1, ← h2]; exact hz0
  have t2 : (L2, L3) ∈ T2 := by rw [← h2, ← h3, ← e1]; exact hz'
  have t3' : (L3, L1) ∈ T2 := by rw [← h3, ← h1, ← e3', ← e2]; exact hz''
  have d1 : d L1 = 2 := (m2 _ t1).2.1
  have d2 : d L2 = 2 := (m2 _ t2).2.1
  have d3 : d L3 = 2 := (m2 _ t3').2.1
  have n12 : L1 ≠ L2 := (m2 _ t1).2.2.2
  have n23 : L2 ≠ L3 := (m2 _ t2).2.2.2
  have n31 : L3 ≠ L1 := (m2 _ t3').2.2.2
  have l1 : L1 ≤ H0 := hz _ t1
  have l2 : L2 ≤ H0 := hz _ t2
  have l3 : L3 ≤ H0 := hz _ t3'
  have cond : ∀ u ∈ F0 ∪ N0, (u.2 = L1 ∨ u.1 ≤ L2) ∧ (u.2 = L2 ∨ u.1 ≤ L3) ∧
      (u.2 = L3 ∨ u.1 ≤ L1) := by
    intro u hu
    obtain ⟨x, hx, hx2, rfl⟩ := pre u hu
    have one : ∀ L M' : W, (L, M') ∈ T2 → L ≤ H0 → x.2 ⊓ H0 = L ∨ x.1 ≤ M' := by
      intro L M' h hL
      have ne : x ≠ (L, M') := fun e => by
        have h1 := (m2 _ h).2.1
        rw [← e] at h1
        have := (m1 x hx).2.1
        omega
      rcases hM.2 x (m1 x hx).1 (L, M') (m2 _ h).1 ne with k | k
      · exact .inr k
      · exact .inl (eqf (le_inf k hL) (by rw [dm x hx hx2, (m2 _ h).2.1])).symm
    exact ⟨one L1 L2 t1 l1, one L2 L3 t2 l2, one L3 L1 t3' l3⟩
  have dP : d (L1 ⊓ L2 : W) = 1 := inf_lines d1 d2 dH l1 l2 n12
  have dQ : d (L2 ⊓ L3 : W) = 1 := inf_lines d2 d3 dH l2 l3 n23
  have dR : d (L3 ⊓ L1 : W) = 1 := inf_lines d3 d1 dH l3 l1 n31
  have du : ∀ u ∈ F0 ∪ N0, d u.1 = 1 := by
    intro u hu
    obtain ⟨x, hx, _, rfl⟩ := pre u hu
    exact (m1 x hx).2.1
  have nn : ∀ u ∈ N0, u.2 ≠ L1 ∧ u.2 ≠ L2 ∧ u.2 ≠ L3 ∧ u.1 ≤ L1 ∧ u.1 ≤ L2 ∧ u.1 ≤ L3 := by
    intro u hu
    have c := cond u (mem_union_right _ hu)
    have a := (uN u hu).2.2
    have k1 : u.2 ≠ L1 := fun e => by
      rcases c.2.2 with h | h
      · exact n31 (h.symm.trans e)
      · exact a (h.trans e.ge)
    have k2 : u.2 ≠ L2 := fun e => by
      rcases c.1 with h | h
      · exact n12 (h.symm.trans e)
      · exact a (h.trans e.ge)
    have k3 : u.2 ≠ L3 := fun e => by
      rcases c.2.1 with h | h
      · exact n23 (h.symm.trans e)
      · exact a (h.trans e.ge)
    exact ⟨k1, k2, k3, c.2.2.resolve_left k3, c.1.resolve_left k1, c.2.1.resolve_left k2⟩
  have fc : ∀ u ∈ F0, (u.2 ≠ L1 ∧ u.2 ≠ L2 ∧ u.2 ≠ L3 ∧ u.1 ≤ L1 ∧ u.1 ≤ L2 ∧ u.1 ≤ L3) ∨
      (u.2 = L1 ∧ u.1 ≤ L3 ⊓ L1) ∨ (u.2 = L2 ∧ u.1 ≤ L1 ⊓ L2) ∨
      (u.2 = L3 ∧ u.1 ≤ L2 ⊓ L3) := by
    intro u hu
    have c := cond u (mem_union_left _ hu)
    have f := (uF u hu).2.2
    by_cases k1 : u.2 = L1
    · have : u.1 ≤ L3 := c.2.1.resolve_left fun h => n12 (k1.symm.trans h)
      exact .inr (.inl ⟨k1, le_inf this (f.trans k1.le)⟩)
    by_cases k2 : u.2 = L2
    · have : u.1 ≤ L1 := c.2.2.resolve_left fun h => n23 (k2.symm.trans h)
      exact .inr (.inr (.inl ⟨k2, le_inf this (f.trans k2.le)⟩))
    by_cases k3 : u.2 = L3
    · have : u.1 ≤ L2 := c.1.resolve_left fun h => n31 (k3.symm.trans h)
      exact .inr (.inr (.inr ⟨k3, le_inf this (f.trans k3.le)⟩))
    exact .inl ⟨k1, k2, k3, c.2.2.resolve_left k3, c.1.resolve_left k1, c.2.1.resolve_left k2⟩
  by_cases con : L1 ⊓ L2 ≤ L3
  · have eQ : L1 ⊓ L2 = L2 ⊓ L3 := eqf (le_inf inf_le_right con) (by rw [dP, dQ])
    have eR : L1 ⊓ L2 = L3 ⊓ L1 := eqf (le_inf con inf_le_left) (by rw [dP, dR])
    have atP : ∀ u ∈ F0 ∪ N0, u.1 = L1 ⊓ L2 := by
      intro u hu
      refine eqf ?_ (by rw [du u hu, dP])
      rcases mem_union.1 hu with h | h
      · rcases fc u h with k | k | k | k
        · exact le_inf k.2.2.2.1 k.2.2.2.2.1
        · exact k.2.trans eR.ge
        · exact k.2
        · exact k.2.trans eQ.ge
      · exact le_inf (nn u h).2.2.2.1 (nn u h).2.2.2.2.1
    have n1 : N0.card ≤ 1 := card_le_one.2 fun u hu v hv => by
      have e : u.1 = v.1 := (atP u (mem_union_right _ hu)).trans (atP v (mem_union_right _ hv)).symm
      by_contra hne
      rcases uadj u (mem_union_right _ hu) v (mem_union_right _ hv) hne with h | h
      · exact (uN v hv).2.2 (e ▸ h)
      · exact (uN u hu).2.2 (e.symm ▸ h)
    have f1 : F0.card ≤ q + 1 := by
      have same : ∀ u ∈ F0, ∀ v ∈ F0, u.1 = v.1 := fun u hu v hv =>
        (atP u (mem_union_left _ hu)).trans (atP v (mem_union_left _ hv)).symm
      rw [← card_snd F0 same]
      refine mid2 (A := L1 ⊓ L2) (B := H0) (inf_le_left.trans l1) (by rw [dH, dP]) _ fun C hC => ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hC
      have a := uF u hu
      refine ⟨?_, a.2.1.2.1, by rw [dP, a.2.1.2.2, finrank_bot]⟩
      rw [← atP u (mem_union_left _ hu)]
      exact a.2.2
    have : q * F0.card ≤ q * (q + 1) := Nat.mul_le_mul_left _ f1
    linarith
  · have n0 : N0.card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro u hu
      have a := nn u hu
      have : u.1 = L1 ⊓ L2 := eqf (le_inf a.2.2.2.1 a.2.2.2.2.1)
        (by rw [du u (mem_union_right _ hu), dP])
      exact con (this ▸ a.2.2.2.2.2)
    have f3 : F0.card ≤ 3 := by
      have mem3 : ∀ u ∈ F0, (u.2 = L1 ∧ u.1 = L3 ⊓ L1) ∨ (u.2 = L2 ∧ u.1 = L1 ⊓ L2) ∨
          (u.2 = L3 ∧ u.1 = L2 ⊓ L3) := by
        intro u hu
        have dv := du u (mem_union_left _ hu)
        rcases fc u hu with k | k | k | k
        · have : u.1 = L1 ⊓ L2 := eqf (le_inf k.2.2.2.1 k.2.2.2.2.1) (by rw [dv, dP])
          exact absurd (this ▸ k.2.2.2.2.2) con
        · exact .inl ⟨k.1, eqf k.2 (by rw [dv, dR])⟩
        · exact .inr (.inl ⟨k.1, eqf k.2 (by rw [dv, dP])⟩)
        · exact .inr (.inr ⟨k.1, eqf k.2 (by rw [dv, dQ])⟩)
      have inj : Set.InjOn Prod.snd (F0 : Set (W × W)) := by
        intro u hu v hv e
        refine Prod.ext ?_ e
        rcases mem3 u hu with a | a | a <;> rcases mem3 v hv with b | b | b
        all_goals first
          | exact a.2.trans b.2.symm
          | exact absurd (a.1.symm.trans (e.trans b.1)) n12
          | exact absurd (a.1.symm.trans (e.trans b.1)) n12.symm
          | exact absurd (a.1.symm.trans (e.trans b.1)) n23
          | exact absurd (a.1.symm.trans (e.trans b.1)) n23.symm
          | exact absurd (a.1.symm.trans (e.trans b.1)) n31
          | exact absurd (a.1.symm.trans (e.trans b.1)) n31.symm
      have sub : F0.image Prod.snd ⊆ {L1, L2, L3} := by
        intro C hC
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hC
        rcases mem3 u hu with a | a | a <;> simp [a.1]
      have h1 := card_le_card sub
      rw [card_image_of_injOn inj] at h1
      exact le_trans h1 card_le_three
    have : q * F0.card ≤ q * 3 := Nat.mul_le_mul_left _ f3
    linarith

set_option maxHeartbeats 1000000 in
theorem caseLine {M T1 T2 : Finset (W × W)} (hM : IsCl M)
    (hmax : ∀ r, Valid r → (∀ y ∈ M, y ≠ r → Adj r y) → r ∈ M) (m1 : ∀ x ∈ T1, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3)
    (m2 : ∀ x ∈ T2, x ∈ M ∧ d x.1 = 2 ∧ d x.2 = 2 ∧ x.1 ≠ x.2) (z3 : T2.card ≤ 3)
    (full : ¬∃ H0 : W, d H0 = 3 ∧ ∀ p : W, d p = 1 → p ≤ H0 → (p, H0) ∈ M)
    (line : ∃ H p p' : W, d H = 3 ∧ (p, H) ∈ M ∧ (p', H) ∈ M ∧ p ≤ H ∧ p' ≤ H ∧
      d p = 1 ∧ d p' = 1 ∧ p ≠ p') :
    T1.card + T2.card ≤ 3 * q ^ 2 + 2 * q + 6 := by
  have hq := two_le (F := F)
  have hqq : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
  have adjT : ∀ x ∈ T1, ∀ p H : W, (p, H) ∈ M → x ≠ (p, H) → x.1 ≤ H ∨ p ≤ x.2 :=
    fun x hx p H h ne => hM.2 x (m1 x hx).1 (p, H) h ne
  have memM : ∀ x : W × W, ∀ H : W, x ∈ M → x.2 = H → (x.1, H) ∈ M := by
    intro x H hx e
    rw [← e]
    exact hx
  have zadj : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → x.1 = y.2 ∨ y.1 = x.2 := by
    intro x hx y hy hne
    have a := m2 x hx
    have b := m2 y hy
    rcases hM.2 x a.1 y b.1 hne with h | h
    · exact .inl (eqf h (by rw [a.2.1, b.2.2.1]))
    · exact .inr (eqf h (by rw [b.2.1, a.2.2.1]))
  have zne : ∀ x ∈ T2, x.1 ≠ x.2 := fun x hx => (m2 x hx).2.2.2
  have Ez := edges T2 (fun x => x.1) (fun x => x.2) zne zadj
  have clos_pt := clos_pt hM hmax
  have notfull : ∀ H : W, d H = 3 → (∀ p : W, d p = 1 → p ≤ H → (p, H) ∈ M) → False :=
    fun H dH h => full ⟨H, dH, h⟩
  have online : ∀ H p p' r : W, d H = 3 → (p, H) ∈ M → (p', H) ∈ M → (r, H) ∈ M → p ≤ H →
      p' ≤ H → r ≤ H → d p = 1 → d p' = 1 → d r = 1 → p ≠ p' → r ≤ p ⊔ p' := by
    intro H p p' r dH h h' hr lp lp' lr dp dp' dr ne
    by_contra hc
    refine notfull H dH fun s ds ls => ?_
    have dL : d (p ⊔ p' : W) = 2 := sup_pts dp dp' ne
    have lL : p ⊔ p' ≤ H := sup_le lp lp'
    by_cases c : s ≤ p ⊔ p'
    · exact clos_pt p p' s H h h' lp lp' ds dH c
    by_cases e : s = r
    · rw [e]
      exact hr
    have dsr : d (s ⊔ r : W) = 2 := sup_pts ds dr e
    have lsr : s ⊔ r ≤ H := sup_le ls lr
    have dt : d ((p ⊔ p') ⊓ (s ⊔ r) : W) = 1 :=
      inf_lines dL dsr dH lL lsr fun k => hc (k ▸ le_sup_right)
    have ht : ((p ⊔ p') ⊓ (s ⊔ r), H) ∈ M :=
      clos_pt p p' _ H h h' lp lp' dt dH inf_le_left
    have ne' : (p ⊔ p') ⊓ (s ⊔ r) ≠ r := fun k => hc (k ▸ inf_le_left)
    have e2 : (p ⊔ p') ⊓ (s ⊔ r) ⊔ r = s ⊔ r := eqf (sup_le inf_le_right le_sup_right)
      (by rw [dsr, sup_pts dt dr ne'])
    exact clos_pt _ r s H ht hr (inf_le_left.trans lL) lr ds dH (e2.ge.trans' le_sup_left)
  obtain ⟨H, p, p', dH, hp, hp', lp, lp', dp, dp', ne⟩ := line
  have dL : d (p ⊔ p' : W) = 2 := sup_pts dp dp' ne
  have lL : p ⊔ p' ≤ H := sup_le lp lp'
  obtain ⟨L0, eL⟩ : ∃ L : W, p ⊔ p' = L := ⟨_, rfl⟩
  rw [eL] at dL lL
  have onL : ∀ r : W, d r = 1 → r ≤ L0 → (r, H) ∈ M := fun r dr hr =>
    clos_pt p p' r H hp hp' lp lp' dr dH (eL ▸ hr)
  set Bs := T1.filter fun x => x.2 = H ∧ x.1 ≤ x.2 with hBs
  set E := T1.filter fun x => x.2 ≠ H ∧ x.1 ≤ x.2 ∧ ¬x.1 ≤ H with hE
  set R := T1.filter fun x => x.2 ≠ H ∧ x.1 ≤ x.2 ∧ x.1 ≤ H with hR
  set N1 := T1.filter fun x => ¬x.1 ≤ x.2 ∧ x.1 ≤ H with hN1
  set N2 := T1.filter fun x => ¬x.1 ≤ x.2 ∧ ¬x.1 ≤ H with hN2
  have cT : T1.card ≤ Bs.card + E.card + R.card + N1.card + N2.card := by
    have sub : T1 ⊆ Bs ∪ E ∪ R ∪ N1 ∪ N2 := by
      intro x hx
      by_cases a : x.1 ≤ x.2
      · by_cases c : x.2 = H
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_filter.2 ⟨hx, c, a⟩))))
        by_cases b : x.1 ≤ H
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.2 ⟨hx, c, a, b⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.2 ⟨hx, c, a, b⟩))))
      · by_cases b : x.1 ≤ H
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩)
    have h1 := card_le_card sub
    have h2 := card_union_le (Bs ∪ E ∪ R ∪ N1) N2
    have h3 := card_union_le (Bs ∪ E ∪ R) N1
    have h4 := card_union_le (Bs ∪ E) R
    have h5 := card_union_le Bs E
    omega
  have mE : ∀ x ∈ E, x ∈ T1 ∧ x.2 ≠ H ∧ x.1 ≤ x.2 ∧ ¬x.1 ≤ H := fun x hx => mem_filter.1 hx
  have mR : ∀ x ∈ R, x ∈ T1 ∧ x.2 ≠ H ∧ x.1 ≤ x.2 ∧ x.1 ≤ H := fun x hx => mem_filter.1 hx
  have mN1 : ∀ x ∈ N1, x ∈ T1 ∧ ¬x.1 ≤ x.2 ∧ x.1 ≤ H := fun x hx => mem_filter.1 hx
  have mN2 : ∀ x ∈ N2, x ∈ T1 ∧ ¬x.1 ≤ x.2 ∧ ¬x.1 ≤ H := fun x hx => mem_filter.1 hx
  have cB : Bs.card ≤ q + 1 := by
    have same : ∀ x ∈ Bs, ∀ y ∈ Bs, x.2 = y.2 := fun x hx y hy => by
      rw [(mem_filter.1 hx).2.1, (mem_filter.1 hy).2.1]
    rw [← card_fst Bs same]
    refine mid2 (bot_le : ⊥ ≤ L0) (by rw [finrank_bot, dL]) _ fun C hC => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    rw [hBs, mem_filter] at hx
    have a := m1 x hx.1
    refine ⟨bot_le, ?_, by rw [finrank_bot, a.2.1]⟩
    rw [← eL]
    exact online H p p' x.1 dH hp hp' (memM x H a.1 hx.2.1) lp lp' (hx.2.1 ▸ hx.2.2) dp dp'
      a.2.1 ne
  have over : ∀ x ∈ T1, ¬x.1 ≤ H → L0 ≤ x.2 := by
    intro x hx c
    refine le_of_points fun r dr hr => ?_
    rcases adjT x hx r H (onL r dr hr) (fun e => c (by rw [e]; exact hr.trans lL)) with k | k
    · exact absurd k c
    · exact k
  have sameE : ∀ x ∈ E, ∀ y ∈ E, x.2 = y.2 := by
    intro x hx y hy
    by_contra hne
    have a := mE x hx
    have b := mE y hy
    have e1 : L0 = x.2 ⊓ y.2 := eqf (le_inf (over x a.1 a.2.2.2) (over y b.1 b.2.2.2))
      (by rw [inf_planes (m1 x a.1).2.2 (m1 y b.1).2.2 hne, dL])
    rcases hM.2 x (m1 x a.1).1 y (m1 y b.1).1 (fun e => hne (by rw [e])) with h | h
    · exact a.2.2.2 ((le_inf a.2.2.1 h).trans (e1.ge.trans lL))
    · exact b.2.2.2 ((le_inf h b.2.2.1).trans (e1.ge.trans lL))
  have cE : E.card ≤ q := by
    rcases Nat.lt_or_ge E.card 2 with h | h
    · omega
    obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.1 (show 1 < E.card by omega)
    have a := mE e1 he1
    have b := mE e2 he2
    have s12 := sameE e1 he1 e2 he2
    have ne12 : e1.1 ≠ e2.1 := fun k => h12 (Prod.ext k s12)
    have d1 := (m1 e1 a.1).2.1
    have d2 := (m1 e2 b.1).2.1
    have dL1 : d (e1.1 ⊔ e2.1 : W) = 2 := sup_pts d1 d2 ne12
    have nL1 : ¬e1.1 ⊔ e2.1 ≤ H := fun k => a.2.2.2 (le_sup_left.trans k)
    rw [← card_fst E sameE]
    have o := off (U := (e1.1 ⊔ e2.1) ⊓ H) (B := e1.1 ⊔ e2.1) inf_le_left (k := 1)
      (inf_line_plane dL1 dH nL1) dL1 (E.image Prod.fst) fun C hC => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
        have c := mE x hx
        have sx := sameE x hx e1 he1
        refine ⟨?_, (m1 x c.1).2.1, fun k => c.2.2.2 (k.trans inf_le_right)⟩
        exact online e1.2 e1.1 e2.1 x.1 (m1 e1 a.1).2.2 (m1 e1 a.1).1
          (memM e2 e1.2 (m1 e2 b.1).1 s12.symm) (memM x e1.2 (m1 x c.1).1 sx) a.2.2.1
          (s12 ▸ b.2.2.1) (sx ▸ c.2.2.1) d1 d2 (m1 x c.1).2.1 ne12
    rwa [pow_one] at o
  set φ : W × W → W × W := fun x => (x.1, x.2 ⊓ H) with hφ
  have n1H : ∀ x ∈ N1, x.2 ≠ H := fun x hx e => (mN1 x hx).2.1 (e ▸ (mN1 x hx).2.2)
  have dm : ∀ x ∈ T1, x.2 ≠ H → d (x.2 ⊓ H : W) = 2 := fun x hx h =>
    inf_planes (m1 x hx).2.2 dH h
  have cR : R.card ≤ q * (R.image φ).card := by
    refine card_le_mul_card_image R q fun a ha => ?_
    obtain ⟨x0, hx0, e0⟩ := mem_image.1 ha
    have same : ∀ x ∈ R.filter (fun x => φ x = a), ∀ y ∈ R.filter (fun x => φ x = a),
        x.1 = y.1 := fun x hx y hy =>
      (congrArg Prod.fst (mem_filter.1 hx).2).trans (congrArg Prod.fst (mem_filter.1 hy).2).symm
    rw [← card_snd _ same]
    have b := mR x0 hx0
    have ea : x0.2 ⊓ H = a.2 := (congrArg Prod.snd e0 :)
    refine planes2' (m := a.2) (H := H) (by rw [← ea]; exact dm x0 b.1 b.2.1) dH
      (by rw [← ea]; exact inf_le_right) _ fun K hK => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hK
    rw [mem_filter] at hx
    have c := mR x hx.1
    have ex : x.2 ⊓ H = a.2 := (congrArg Prod.snd hx.2 :)
    exact ⟨(m1 x c.1).2.2, by rw [← ex]; exact inf_le_left, c.2.1⟩
  have injN : ∀ x ∈ N1, ∀ y ∈ N1, φ x = φ y → x = y := by
    intro x hx y hy e
    have a := mN1 x hx
    have b := mN1 y hy
    have e1 : x.1 = y.1 := (congrArg Prod.fst e :)
    by_contra hne
    rcases hM.2 x (m1 x a.1).1 y (m1 y b.1).1 hne with h | h
    · exact b.2.1 (e1 ▸ h)
    · exact a.2.1 (e1.symm ▸ h)
  have cN : (N1.image φ).card = N1.card := card_image_of_injOn fun x hx y hy => injN x hx y hy
  set F0 := R.image φ with hF0
  set N0 := N1.image φ with hN0
  have mF0 : ∀ u ∈ F0, ∃ x ∈ R, φ x = u := fun u hu => mem_image.1 hu
  have mN0 : ∀ u ∈ N0, ∃ x ∈ N1, φ x = u := fun u hu => mem_image.1 hu
  have pre : ∀ u ∈ F0 ∪ N0, ∃ x ∈ T1, x.2 ≠ H ∧ x.1 ≤ H ∧ φ x = u := by
    intro u hu
    rcases mem_union.1 hu with h | h
    · obtain ⟨x, hx, e⟩ := mF0 u h
      exact ⟨x, (mR x hx).1, (mR x hx).2.1, (mR x hx).2.2.2, e⟩
    · obtain ⟨x, hx, e⟩ := mN0 u h
      exact ⟨x, (mN1 x hx).1, n1H x hx, (mN1 x hx).2.2, e⟩
  have uF : ∀ u ∈ F0, Inc ⊥ H u.1 u.2 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mF0 u hu
    have a := mR x hx
    exact ⟨ptS a.2.2.2 (m1 x a.1).2.1, lnS inf_le_right (dm x a.1 a.2.1), le_inf a.2.2.1 a.2.2.2⟩
  have uN : ∀ u ∈ N0, Pt ⊥ H u.1 ∧ Ln ⊥ H u.2 ∧ ¬u.1 ≤ u.2 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mN0 u hu
    have a := mN1 x hx
    exact ⟨ptS a.2.2 (m1 x a.1).2.1, lnS inf_le_right (dm x a.1 (n1H x hx)),
      fun h => a.2.1 (h.trans inf_le_left)⟩
  have uadj : ∀ u ∈ F0 ∪ N0, ∀ v ∈ F0 ∪ N0, u ≠ v → u.1 ≤ v.2 ∨ v.1 ≤ u.2 := by
    intro u hu v hv huv
    obtain ⟨x, hx, _, hx3, rfl⟩ := pre u hu
    obtain ⟨y, hy, _, hy3, rfl⟩ := pre v hv
    rcases hM.2 x (m1 x hx).1 y (m1 y hy).1 (fun e => huv (e ▸ rfl)) with h | h
    · exact .inl (le_inf h hx3)
    · exact .inr (le_inf h hy3)
  have B := inPlane (secS dH) id F0 N0 uF uN Function.injective_id.injOn
    Function.injective_id.injOn uadj q (by omega)
  have dn : ∀ x ∈ N2, d (L0 ⊔ x.1 : W) = 3 := fun x hx =>
    sup_line_pt dL (m1 x (mN2 x hx).1).2.1 fun k => (mN2 x hx).2.2 (k.trans lL)
  have En := edges N2 (fun x => L0 ⊔ x.1) (fun x => x.2)
    (fun x hx h => (mN2 x hx).2.1 (le_sup_right.trans h.le))
    (fun x hx y hy e => by
      have a := mN2 x hx
      have b := mN2 y hy
      rcases hM.2 x (m1 x a.1).1 y (m1 y b.1).1 e with h | h
      · exact .inl (eqf (sup_le (over y b.1 b.2.2) h) (by rw [(m1 y b.1).2.2, dn x hx]))
      · exact .inr (eqf (sup_le (over x a.1 a.2.2) h) (by rw [(m1 x a.1).2.2, dn y hy])))
  have cN2 : N2.card ≤ q := by
    have inj : Set.InjOn (fun x : W × W => L0 ⊔ x.1) N2 := fun x hx y hy e => En.2.1 x hx y hy e
    rw [← card_image_of_injOn inj]
    refine planes2' dL dH lL _ fun K hK => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hK
    exact ⟨dn x hx, le_sup_left, fun k => (mN2 x hx).2.2 (le_sup_right.trans k.le)⟩
  have n23 := En.1
  have qF : q * F0.card ≤ q * (2 * q + 1) := Nat.mul_le_mul_left _ B.1
  have B2 := B.2
  rcases Nat.lt_or_ge q 3 with q2 | q3
  swap
  · have : q * 3 ≤ q * q := Nat.mul_le_mul_left _ q3
    linarith
  have eq2 : q = 2 := by omega
  have b5 : F0.card ≤ 5 := by have := B.1; omega
  have B3 : 2 * F0.card + N1.card ≤ 13 := by
    rw [eq2] at B2
    omega
  rw [eq2] at cR cN2 cB cE
  rcases Nat.lt_or_ge T2.card 3 with t | t
  · rw [eq2]
    omega
  rcases Nat.lt_or_ge E.card 2 with te | te
  · rw [eq2]
    omega
  have e3 : T2.card = 3 := by omega
  obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.1 (show 1 < E.card by omega)
  have a := mE e1 he1
  have b := mE e2 he2
  have s12 := sameE e1 he1 e2 he2
  have ne12 : e1.1 ≠ e2.1 := fun k => h12 (Prod.ext k s12)
  have d1 := (m1 e1 a.1).2.1
  have d2 := (m1 e2 b.1).2.1
  obtain ⟨L1, eL1⟩ : ∃ L : W, e1.1 ⊔ e2.1 = L := ⟨_, rfl⟩
  have dL1 : d L1 = 2 := eL1 ▸ sup_pts d1 d2 ne12
  have nL1 : ¬L1 ≤ H := fun k => a.2.2.2 ((eL1 ▸ le_sup_left : e1.1 ≤ L1).trans k)
  have K0L : L0 ≤ e1.2 := over e1 a.1 a.2.2.2
  have eK : L0 = e1.2 ⊓ H := eqf (le_inf K0L lL) (by rw [inf_planes (m1 e1 a.1).2.2 dH a.2.1, dL])
  have zH : ∀ z ∈ T2, z.2 ≠ L0 → z.1 ≤ H := by
    intro z hz hne
    by_contra hc
    have : L0 ≤ z.2 := le_of_points fun r dr hr => by
      have nz : z ≠ (r, H) := fun e => by
        have h1 := (m2 z hz).2.1
        rw [e] at h1
        change d r = 2 at h1
        omega
      rcases hM.2 z (m2 z hz).1 (r, H) (onL r dr hr) nz with k | k
      · exact absurd k hc
      · exact k
    exact hne (eqf this (by rw [(m2 z hz).2.2.1, dL])).symm
  have zK : ∀ z ∈ T2, z.2 ≠ L1 → z.1 ≤ e1.2 := by
    intro z hz hne
    by_contra hc
    have one : ∀ e ∈ E, e.1 ≤ z.2 := by
      intro e he
      have c := mE e he
      have nz : z ≠ e := fun h => by
        have h1 := (m2 z hz).2.1
        rw [h, (m1 e c.1).2.1] at h1
        omega
      rcases hM.2 z (m2 z hz).1 e (m1 e c.1).1 nz with k | k
      · exact absurd (k.trans (sameE e he e1 he1).le) hc
      · exact k
    exact hne (eqf (eL1 ▸ sup_le (one e1 he1) (one e2 he2)) (by rw [(m2 z hz).2.2.1, dL1])).symm
  have both : ∀ z ∈ T2, z.2 ≠ L0 → z.2 ≠ L1 → z.1 = L0 := by
    intro z hz h0 h1
    exact eqf ((le_inf (zK z hz h1) (zH z hz h0)).trans eK.ge) (by rw [(m2 z hz).2.1, dL])
  have ex : ∃ z ∈ T2, z.2 ≠ L0 ∧ z.2 ≠ L1 := by
    by_contra hc
    push Not at hc
    have inj : Set.InjOn Prod.snd (T2 : Set (W × W)) := fun x hx y hy e => Ez.2.2 x hx y hy e
    have sub : T2.image Prod.snd ⊆ {L0, L1} := by
      intro C hC
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hC
      rw [mem_insert, mem_singleton]
      by_cases k : z.2 = L0
      · exact .inl k
      · exact .inr (hc z hz k)
    have h1 := card_le_card sub
    rw [card_image_of_injOn inj] at h1
    have := le_trans h1 card_le_two
    omega
  obtain ⟨z, hz, z0, z1⟩ := ex
  have zfst : z.1 = L0 := both z hz z0 z1
  obtain ⟨z', hz', z'', hz'', t1, t2, t3⟩ := tri e3 zne zadj hz
  have c1 : z'.2 = L1 := by
    by_contra hc
    have h0 : z'.2 ≠ L0 := fun k => zne z'' hz'' (t3.trans (k.trans (zfst.symm.trans t2.symm)))
    have := both z' hz' h0 hc
    exact zne z hz (zfst.trans (this.symm.trans t1))
  have bH : z'.1 ≤ H := zH z' hz' fun k => nL1 (by rw [← c1, k]; exact lL)
  have db : d z'.1 = 2 := (m2 z' hz').2.1
  have dπ : d (L1 ⊓ H : W) = 1 := inf_line_plane dL1 dH nL1
  have cond : ∀ u ∈ F0 ∪ N0, u.2 = z'.1 ∨ u.1 = L1 ⊓ H := by
    intro u hu
    obtain ⟨x, hx, hx2, hx3, rfl⟩ := pre u hu
    have nz : x ≠ z' := fun e => by
      rw [← e, (m1 x hx).2.1] at db
      omega
    rcases hM.2 x (m1 x hx).1 z' (m2 z' hz').1 nz with k | k
    · exact .inr (eqf (le_inf (c1 ▸ k) hx3) (by rw [dπ, (m1 x hx).2.1]))
    · exact .inl (eqf (le_inf k bH) (by rw [dm x hx hx2, db])).symm
  have n2' : N0.card ≤ 2 := by
    have sub : N0 ⊆ (N0.filter fun u => u.2 = z'.1) ∪ (N0.filter fun u => u.1 = L1 ⊓ H) := by
      intro u hu
      rcases cond u (mem_union_right _ hu) with k | k
      · exact mem_union_left _ (mem_filter.2 ⟨hu, k⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hu, k⟩)
    have c1' : (N0.filter fun u => u.2 = z'.1).card ≤ 1 := card_le_one.2 fun u hu v hv => by
      rw [mem_filter] at hu hv
      have e : u.2 = v.2 := hu.2.trans hv.2.symm
      by_contra hne
      rcases uadj u (mem_union_right _ hu.1) v (mem_union_right _ hv.1) hne with h | h
      · exact (uN u hu.1).2.2 (e ▸ h)
      · exact (uN v hv.1).2.2 (e.symm ▸ h)
    have c2' : (N0.filter fun u => u.1 = L1 ⊓ H).card ≤ 1 := card_le_one.2 fun u hu v hv => by
      rw [mem_filter] at hu hv
      have e : u.1 = v.1 := hu.2.trans hv.2.symm
      by_contra hne
      rcases uadj u (mem_union_right _ hu.1) v (mem_union_right _ hv.1) hne with h | h
      · exact (uN v hv.1).2.2 (e ▸ h)
      · exact (uN u hu.1).2.2 (e.symm ▸ h)
    have h1 := card_le_card sub
    have h2 := card_union_le (N0.filter fun u => u.2 = z'.1) (N0.filter fun u => u.1 = L1 ⊓ H)
    omega
  rw [eq2]
  omega

set_option maxHeartbeats 1000000 in
theorem casePoint {M T1 T2 : Finset (W × W)} (hM : IsCl M)
    (hmax : ∀ r, Valid r → (∀ y ∈ M, y ≠ r → Adj r y) → r ∈ M) (m1 : ∀ x ∈ T1, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3) (z3 : T2.card ≤ 3)
    (line : ¬∃ H p p' : W, d H = 3 ∧ (p, H) ∈ M ∧ (p', H) ∈ M ∧ p ≤ H ∧ p' ≤ H ∧
      d p = 1 ∧ d p' = 1 ∧ p ≠ p') :
    T1.card + T2.card ≤ 3 * q ^ 2 + 2 * q + 6 := by
  have hq := two_le (F := F)
  have hqq : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
  have adjT : ∀ x ∈ T1, ∀ p H : W, (p, H) ∈ M → x ≠ (p, H) → x.1 ≤ H ∨ p ≤ x.2 :=
    fun x hx p H h ne => hM.2 x (m1 x hx).1 (p, H) h ne
  have memM : ∀ x : W × W, ∀ H : W, x ∈ M → x.2 = H → (x.1, H) ∈ M := by
    intro x H hx e
    rw [← e]
    exact hx
  have clos_pl := clos_pl hM hmax
  have oneflag : ∀ H p p' : W, d H = 3 → (p, H) ∈ M → (p', H) ∈ M → p ≤ H → p' ≤ H →
      d p = 1 → d p' = 1 → p = p' := by
    intro H p p' dH h h' lp lp' dp dp'
    by_contra ne
    exact line ⟨H, p, p', dH, h, h', lp, lp', dp, dp', ne⟩
  have viaQ : ∀ p0 : W, d p0 = 1 → ∀ X Y : Finset (W × W),
      (∀ x ∈ X, x ∈ T1 ∧ p0 ≤ x.2 ∧ x.1 ≤ x.2 ∧ x.1 ≠ p0) →
      (∀ x ∈ Y, x ∈ T1 ∧ p0 ≤ x.2 ∧ ¬x.1 ≤ x.2) → X.card + Y.card ≤ 2 * q + 4 := by
    intro p0 dp0 X Y hX hY
    set ψ : W × W → W × W := fun x => (p0 ⊔ x.1, x.2) with hψ
    have dj : ∀ x ∈ T1, x.1 ≠ p0 → d (p0 ⊔ x.1 : W) = 2 := fun x hx h =>
      sup_pts dp0 (m1 x hx).2.1 (Ne.symm h)
    have yne : ∀ x ∈ Y, x.1 ≠ p0 := fun x hx e => (hY x hx).2.2 (e ▸ (hY x hx).2.1)
    have inc : ∀ x ∈ X, Inc p0 ⊤ (ψ x).1 (ψ x).2 := fun x hx => by
      have a := hX x hx
      exact ⟨ptQ dp0 le_sup_left (dj x a.1 a.2.2.2), lnQ dp0 a.2.1 (m1 x a.1).2.2,
        sup_le a.2.1 a.2.2.1⟩
    have anti : ∀ x ∈ Y, Pt p0 ⊤ (ψ x).1 ∧ Ln p0 ⊤ (ψ x).2 ∧ ¬(ψ x).1 ≤ (ψ x).2 := fun x hx => by
      have a := hY x hx
      exact ⟨ptQ dp0 le_sup_left (dj x a.1 (yne x hx)), lnQ dp0 a.2.1 (m1 x a.1).2.2,
        fun h => a.2.2 (le_sup_right.trans h)⟩
    have iX : Set.InjOn ψ X := by
      intro x hx y hy e
      have a := hX x hx
      have b := hX y hy
      have e2 : x.2 = y.2 := (congrArg Prod.snd e :)
      refine Prod.ext (oneflag x.2 x.1 y.1 (m1 x a.1).2.2 (m1 x a.1).1
        (memM y x.2 (m1 y b.1).1 e2.symm) a.2.2.1 (e2 ▸ b.2.2.1) (m1 x a.1).2.1
        (m1 y b.1).2.1) e2
    have iY : Set.InjOn ψ Y := by
      intro x hx y hy e
      have a := hY x hx
      have b := hY y hy
      have e1 : p0 ⊔ x.1 = p0 ⊔ y.1 := (congrArg Prod.fst e :)
      have e2 : x.2 = y.2 := (congrArg Prod.snd e :)
      by_contra hne
      rcases hM.2 x (m1 x a.1).1 y (m1 y b.1).1 hne with h | h
      · exact a.2.2 (h.trans e2.ge)
      · exact b.2.2 (h.trans e2.le)
    have pre : ∀ x ∈ X ∪ Y, x ∈ T1 ∧ p0 ≤ x.2 := fun x hx => by
      rcases mem_union.1 hx with h | h
      · exact ⟨(hX x h).1, (hX x h).2.1⟩
      · exact ⟨(hY x h).1, (hY x h).2.1⟩
    have B := inPlane (secQ dp0) ψ X Y inc anti iX iY (fun x hx y hy hne => by
      have a := pre x hx
      have b := pre y hy
      rcases hM.2 x (m1 x a.1).1 y (m1 y b.1).1 hne with h | h
      · exact .inl (sup_le b.2 h)
      · exact .inr (sup_le a.2 h)) 1 le_rfl
    have := B.2
    omega
  by_cases two : ∃ p0 H1 H2 : W, d p0 = 1 ∧ d H1 = 3 ∧ d H2 = 3 ∧ (p0, H1) ∈ M ∧ (p0, H2) ∈ M ∧
      p0 ≤ H1 ∧ p0 ≤ H2 ∧ H1 ≠ H2
  · obtain ⟨p0, H1, H2, dp0, dH1, dH2, h1, h2, l1, l2, ne⟩ := two
    by_cases all : ∀ H : W, d H = 3 → p0 ≤ H → (p0, H) ∈ M
    · set G := T1.filter fun x => x.1 ≤ x.2 with hG
      set NA := T1.filter fun x => ¬x.1 ≤ x.2 ∧ p0 ≤ x.2 with hNA
      set NB := T1.filter fun x => ¬x.1 ≤ x.2 ∧ ¬p0 ≤ x.2 with hNB
      have cT : T1.card ≤ G.card + NA.card + NB.card := by
        have sub : T1 ⊆ G ∪ NA ∪ NB := by
          intro x hx
          by_cases a : x.1 ≤ x.2
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, a⟩))
          by_cases b : p0 ≤ x.2
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩))
          · exact mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩)
        have h1 := card_le_card sub
        have h2 := card_union_le (G ∪ NA) NB
        have h3 := card_union_le G NA
        omega
      have down : ∀ x ∈ T1, ¬p0 ≤ x.2 → x.1 = p0 := by
        intro x hx c
        refine eqf (le_of_planes fun J dJ hJ => ?_) (by rw [(m1 x hx).2.1, dp0])
        rcases adjT x hx p0 J (all J dJ hJ) (fun e => c (by rw [e]; exact hJ)) with k | k
        · exact k
        · exact absurd k c
      have atp : ∀ x ∈ G, x.1 = p0 := by
        intro x hx
        rw [hG, mem_filter] at hx
        have a := m1 x hx.1
        by_cases c : p0 ≤ x.2
        · exact oneflag x.2 x.1 p0 a.2.2 a.1 (all x.2 a.2.2 c) hx.2 c a.2.1 dp0
        · exact down x hx.1 c
      have cG : G.card ≤ q ^ 2 + q + 1 := by
        rw [← card_snd G fun x hx y hy => (atp x hx).trans (atp y hy).symm]
        refine planes1 dp0 _ fun K hK => ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hK
        have hx' := hx
        rw [hG, mem_filter] at hx'
        exact ⟨(m1 x hx'.1).2.2, atp x hx ▸ hx'.2⟩
      have cA := viaQ p0 dp0 ∅ NA (by simp) fun x hx => by
        rw [hNA, mem_filter] at hx
        exact ⟨hx.1, hx.2.2, hx.2.1⟩
      have cNB : NB.card ≤ 1 := card_le_one.2 fun x hx y hy => by
        rw [hNB, mem_filter] at hx hy
        have ex := down x hx.1 hx.2.2
        have ey := down y hy.1 hy.2.2
        by_contra hne
        rcases hM.2 x (m1 x hx.1).1 y (m1 y hy.1).1 hne with h | h
        · exact hy.2.2 (ex ▸ h)
        · exact hx.2.2 (ey ▸ h)
      rw [card_empty] at cA
      have : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
      linarith
    have dL : d (H1 ⊓ H2 : W) = 2 := inf_planes dH1 dH2 ne
    have pL : p0 ≤ H1 ⊓ H2 := le_inf l1 l2
    obtain ⟨L, eL⟩ : ∃ L : W, H1 ⊓ H2 = L := ⟨_, rfl⟩
    rw [eL] at dL pL
    have pencil : ∀ J : W, d J = 3 → L ≤ J → (p0, J) ∈ M := fun J dJ hJ =>
      clos_pl p0 H1 H2 J h1 h2 l1 l2 dp0 dJ (eL ▸ hJ)
    have only : ∀ J : W, d J = 3 → (p0, J) ∈ M → p0 ≤ J → L ≤ J := by
      intro J dJ hJ lJ
      by_contra hc
      refine all fun K dK lK => ?_
      by_cases e : K = J
      · rw [e]
        exact hJ
      have dm : d (K ⊓ J : W) = 2 := inf_planes dK dJ e
      have pm : p0 ≤ K ⊓ J := le_inf lK lJ
      have ds : d (L ⊔ (K ⊓ J) : W) = 3 := by
        have h1 := finrank_sup_add_finrank_inf_eq L (K ⊓ J)
        have h2 : p0 ≤ L ⊓ (K ⊓ J) := le_inf pL pm
        have h3 := finrank_mono (R := F) h2
        have h4 : d (L ⊓ (K ⊓ J) : W) < d L := dlt inf_le_left fun k =>
          hc ((eqf (le_trans k inf_le_right) (by omega)).le.trans inf_le_right)
        omega
      have hs := pencil _ ds le_sup_left
      have e2 : K ⊓ J = (L ⊔ (K ⊓ J)) ⊓ J := eqf (le_inf le_sup_right inf_le_right) (by
        rw [inf_planes ds dJ fun k => hc (le_sup_left.trans k.le), dm])
      exact clos_pl p0 _ J K hs hJ (pL.trans le_sup_left) lJ dp0 dK (e2 ▸ inf_le_left)
    set Bs := T1.filter fun x => x.1 ≤ x.2 ∧ x.1 = p0 with hBs
    set A := T1.filter fun x => x.1 ≤ x.2 ∧ x.1 ≠ p0 ∧ p0 ≤ x.2 with hA
    set B := T1.filter fun x => x.1 ≤ x.2 ∧ x.1 ≠ p0 ∧ ¬p0 ≤ x.2 with hB
    set NA := T1.filter fun x => ¬x.1 ≤ x.2 ∧ p0 ≤ x.2 with hNA
    set NB := T1.filter fun x => ¬x.1 ≤ x.2 ∧ ¬p0 ≤ x.2 with hNB
    have cT : T1.card ≤ Bs.card + A.card + B.card + NA.card + NB.card := by
      have sub : T1 ⊆ Bs ∪ A ∪ B ∪ NA ∪ NB := by
        intro x hx
        by_cases a : x.1 ≤ x.2
        · by_cases c : x.1 = p0
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_filter.2 ⟨hx, a, c⟩))))
          by_cases b : p0 ≤ x.2
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_filter.2 ⟨hx, a, c, b⟩))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_filter.2 ⟨hx, a, c, b⟩)))
        · by_cases b : p0 ≤ x.2
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩))
          · exact mem_union_right _ (mem_filter.2 ⟨hx, a, b⟩)
      have h1 := card_le_card sub
      have h2 := card_union_le (Bs ∪ A ∪ B ∪ NA) NB
      have h3 := card_union_le (Bs ∪ A ∪ B) NA
      have h4 := card_union_le (Bs ∪ A) B
      have h5 := card_union_le Bs A
      omega
    have cB : Bs.card ≤ q + 1 := by
      have same : ∀ x ∈ Bs, ∀ y ∈ Bs, x.1 = y.1 := fun x hx y hy =>
        (mem_filter.1 hx).2.2.trans (mem_filter.1 hy).2.2.symm
      rw [← card_snd Bs same]
      refine planes2 dL _ fun K hK => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hK
      rw [hBs, mem_filter] at hx
      have a := m1 x hx.1
      have hm : (p0, x.2) ∈ M := by rw [← hx.2.2]; exact a.1
      exact ⟨a.2.2, only x.2 a.2.2 hm (hx.2.2 ▸ hx.2.1)⟩
    have low : ∀ x ∈ T1, ¬p0 ≤ x.2 → x.1 ≤ L := by
      intro x hx c
      refine le_of_planes fun J dJ hJ => ?_
      rcases adjT x hx p0 J (pencil J dJ hJ) (fun e => c (by rw [e]; exact pL.trans hJ)) with k | k
      · exact k
      · exact absurd k c
    have cBB : B.card ≤ q := by
      have inj : Set.InjOn Prod.fst (B : Set (W × W)) := by
        intro x hx y hy e
        rw [hB, mem_coe, mem_filter] at hx hy
        have a := m1 x hx.1
        have b := m1 y hy.1
        refine Prod.ext e ?_
        by_contra hne
        have dx := a.2.1
        have dm : d (x.2 ⊓ y.2 : W) = 2 := inf_planes a.2.2 b.2.2 hne
        have ds : d (x.2 ⊓ y.2 ⊔ p0 : W) = 3 :=
          sup_line_pt dm dp0 fun k => hx.2.2.2 (k.trans inf_le_left)
        have hxy : (x.1, y.2) ∈ M := by rw [e]; exact b.1
        have hJ : (x.1, x.2 ⊓ y.2 ⊔ p0) ∈ M := clos_pl x.1 x.2 y.2 _ a.1 hxy hx.2.1
          (e ▸ hy.2.1) dx ds le_sup_left
        have x1L : x.1 ≤ L := low x hx.1 hx.2.2.2
        have eLx : p0 ⊔ x.1 = L := eqf (sup_le pL x1L)
          (by rw [dL, sup_pts dp0 dx (Ne.symm hx.2.2.1)])
        have xJ : x.1 ≤ x.2 ⊓ y.2 ⊔ p0 := (le_inf hx.2.1 (e ▸ hy.2.1)).trans le_sup_left
        have LJ : L ≤ x.2 ⊓ y.2 ⊔ p0 := eLx ▸ sup_le le_sup_right xJ
        have := oneflag _ x.1 p0 ds hJ (pencil _ ds LJ) xJ le_sup_right dx dp0
        exact hx.2.2.1 this
      rw [← card_image_of_injOn inj]
      have o := off (U := p0) (B := L) pL (k := 1) dp0 dL (B.image Prod.fst) fun C hC => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
        rw [hB, mem_filter] at hx
        have a := m1 x hx.1
        refine ⟨low x hx.1 hx.2.2.2, a.2.1, fun k => hx.2.2.1 (pt_eq a.2.1 dp0 k)⟩
      rwa [pow_one] at o
    have cA := viaQ p0 dp0 A NA
      (fun x hx => by
        rw [hA, mem_filter] at hx
        exact ⟨hx.1, hx.2.2.2, hx.2.1, hx.2.2.1⟩)
      (fun x hx => by
        rw [hNA, mem_filter] at hx
        exact ⟨hx.1, hx.2.2, hx.2.1⟩)
    have cNB : NB.card ≤ 3 := by
      have m : ∀ x ∈ NB, x ∈ T1 ∧ ¬x.1 ≤ x.2 ∧ ¬p0 ≤ x.2 := fun x hx => mem_filter.1 hx
      have dc : ∀ x ∈ NB, d (L ⊓ x.2 : W) = 1 := fun x hx =>
        inf_line_plane dL (m1 x (m x hx).1).2.2 fun k => (m x hx).2.2 (pL.trans k)
      refine (edges NB (fun x => x.1) (fun x => L ⊓ x.2)
        (fun x hx h => (m x hx).2.1 (h.le.trans inf_le_right)) fun x hx y hy e => ?_).1
      have a := m x hx
      have b := m y hy
      rcases hM.2 x (m1 x a.1).1 y (m1 y b.1).1 e with h | h
      · exact .inl (eqf (le_inf (low x a.1 a.2.2) h) (by rw [dc y hy, (m1 x a.1).2.1]))
      · exact .inr (eqf (le_inf (low y b.1 b.2.2) h) (by rw [dc x hx, (m1 y b.1).2.1]))
    have : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
    linarith
  have oneplane : ∀ p H H' : W, d p = 1 → d H = 3 → d H' = 3 → (p, H) ∈ M → (p, H') ∈ M →
      p ≤ H → p ≤ H' → H = H' := by
    intro p H H' dp dH dH' h h' l l'
    by_contra ne
    exact two ⟨p, H, H', dp, dH, dH', h, h', l, l', ne⟩
  rcases T1.eq_empty_or_nonempty with he | hne
  · have : T1.card = 0 := by rw [he, card_empty]
    linarith
  obtain ⟨x0, hx0, hflag⟩ : ∃ x0 ∈ T1, x0.1 ≤ x0.2 ∨ ∀ x ∈ T1, ¬x.1 ≤ x.2 := by
    by_cases h : ∃ x ∈ T1, x.1 ≤ x.2
    · obtain ⟨x, hx, f⟩ := h
      exact ⟨x, hx, .inl f⟩
    · push Not at h
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, .inr h⟩
  have a0 := m1 x0 hx0
  obtain ⟨p0, ep⟩ : ∃ p : W, x0.1 = p := ⟨_, rfl⟩
  obtain ⟨H0, eH⟩ : ∃ H : W, x0.2 = H := ⟨_, rfl⟩
  have dp0 : d p0 = 1 := ep ▸ a0.2.1
  have dH0 : d H0 = 3 := eH ▸ a0.2.2
  set A := (T1.erase x0).filter fun x => p0 ≤ x.2 with hA
  set B := (T1.erase x0).filter fun x => ¬p0 ≤ x.2 with hB
  have cT : T1.card ≤ A.card + B.card + 1 := by
    have h1 : A.card + B.card = (T1.erase x0).card := card_filter_add_card_filter_not _
    rw [card_erase_of_mem hx0] at h1
    omega
  have mA : ∀ x ∈ A, x ∈ T1 ∧ x ≠ x0 ∧ p0 ≤ x.2 := fun x hx => by
    rw [hA, mem_filter, mem_erase] at hx
    exact ⟨hx.1.2, hx.1.1, hx.2⟩
  have mB : ∀ x ∈ B, x ∈ T1 ∧ x ≠ x0 ∧ ¬p0 ≤ x.2 := fun x hx => by
    rw [hB, mem_filter, mem_erase] at hx
    exact ⟨hx.1.2, hx.1.1, hx.2⟩
  have cA : A.card ≤ 2 * q + 4 := by
    have h := viaQ p0 dp0 (A.filter fun x => x.1 ≤ x.2) (A.filter fun x => ¬x.1 ≤ x.2)
      (fun x hx => by
        rw [mem_filter] at hx
        have a := mA x hx.1
        refine ⟨a.1, a.2.2, hx.2, fun e => ?_⟩
        rcases hflag with f | f
        · have hm : (p0, x.2) ∈ M := by rw [← e]; exact (m1 x a.1).1
          have hm0 : (p0, H0) ∈ M := by rw [← ep, ← eH]; exact a0.1
          have := oneplane p0 x.2 H0 dp0 (m1 x a.1).2.2 dH0 hm hm0 a.2.2 (by rw [← ep, ← eH]; exact f)
          exact a.2.1 (Prod.ext (e.trans ep.symm) (this.trans eH.symm))
        · exact f x a.1 hx.2)
      (fun x hx => by
        rw [mem_filter] at hx
        have a := mA x hx.1
        exact ⟨a.1, a.2.2, hx.2⟩)
    rwa [card_filter_add_card_filter_not] at h
  have low : ∀ x ∈ B, x.1 ≤ H0 ∧ x.2 ≠ H0 := by
    intro x hx
    have a := mB x hx
    have h1 : x.1 ≤ H0 := by
      rcases hM.2 x (m1 x a.1).1 x0 a0.1 a.2.1 with h | h
      · exact h.trans eH.le
      · exact absurd (ep ▸ h) a.2.2
    refine ⟨h1, fun e => ?_⟩
    rcases hflag with f | f
    · exact a.2.2 (by rw [e, ← ep, ← eH]; exact f)
    · exact f x a.1 (e ▸ h1)
  have cB : B.card ≤ 2 * q + 4 := by
    set φ : W × W → W × W := fun x => (x.1, x.2 ⊓ H0) with hφ
    set X := B.filter fun x => x.1 ≤ x.2 with hX
    set Y := B.filter fun x => ¬x.1 ≤ x.2 with hY
    have mX : ∀ x ∈ X, x ∈ B ∧ x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have mY : ∀ x ∈ Y, x ∈ B ∧ ¬x.1 ≤ x.2 := fun x hx => mem_filter.1 hx
    have dm : ∀ x ∈ B, d (x.2 ⊓ H0 : W) = 2 := fun x hx =>
      inf_planes (m1 x (mB x hx).1).2.2 dH0 (low x hx).2
    have pre : ∀ x ∈ X ∪ Y, x ∈ B := fun x hx => by
      rcases mem_union.1 hx with h | h
      · exact (mX x h).1
      · exact (mY x h).1
    have inc : ∀ x ∈ X, Inc ⊥ H0 (φ x).1 (φ x).2 := fun x hx => by
      have a := mX x hx
      exact ⟨ptS (low x a.1).1 (m1 x (mB x a.1).1).2.1, lnS inf_le_right (dm x a.1),
        le_inf a.2 (low x a.1).1⟩
    have anti : ∀ x ∈ Y, Pt ⊥ H0 (φ x).1 ∧ Ln ⊥ H0 (φ x).2 ∧ ¬(φ x).1 ≤ (φ x).2 := fun x hx => by
      have a := mY x hx
      exact ⟨ptS (low x a.1).1 (m1 x (mB x a.1).1).2.1, lnS inf_le_right (dm x a.1),
        fun h => a.2 (h.trans inf_le_left)⟩
    have iX : Set.InjOn φ X := by
      intro x hx y hy e
      have a := mX x hx
      have b := mX y hy
      have e1 : x.1 = y.1 := (congrArg Prod.fst e :)
      have ax := m1 x (mB x a.1).1
      have ay := m1 y (mB y b.1).1
      have hm : (x.1, y.2) ∈ M := by rw [e1]; exact ay.1
      exact Prod.ext e1 (oneplane x.1 x.2 y.2 ax.2.1 ax.2.2 ay.2.2 ax.1 hm a.2 (e1 ▸ b.2))
    have iY : Set.InjOn φ Y := by
      intro x hx y hy e
      have a := mY x hx
      have b := mY y hy
      have e1 : x.1 = y.1 := (congrArg Prod.fst e :)
      have ax := m1 x (mB x a.1).1
      have ay := m1 y (mB y b.1).1
      by_contra hne
      rcases hM.2 x ax.1 y ay.1 hne with h | h
      · exact b.2 (e1 ▸ h)
      · exact a.2 (e1.symm ▸ h)
    have P := inPlane (secS dH0) φ X Y inc anti iX iY (fun x hx y hy hne => by
      have a := pre x hx
      have b := pre y hy
      rcases hM.2 x (m1 x (mB x a).1).1 y (m1 y (mB y b).1).1 hne with h | h
      · exact .inl (le_inf h (low x a).1)
      · exact .inr (le_inf h (low y b).1)) 1 le_rfl
    have h1 : X.card + Y.card = B.card := card_filter_add_card_filter_not _
    have := P.2
    omega
  have : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
  linarith

theorem caseNondiag {M : Finset (W × W)} (hM : IsCl M)
    (hmax : ∀ r, Valid r → (∀ y ∈ M, y ≠ r → Adj r y) → r ∈ M) (no3 : ∀ x ∈ M, d x.1 ≠ 3)
    (nod : ∀ x ∈ M, d x.1 = 2 → x.1 ≠ x.2) : M.card ≤ 3 * q ^ 2 + 2 * q + 6 := by
  have hq := two_le (F := F)
  have hqq : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
  set T1 := M.filter fun x => d x.1 = 1 with hT1
  set T2 := M.filter fun x => ¬d x.1 = 1 with hT2
  have split : T1.card + T2.card = M.card := card_filter_add_card_filter_not _
  have m1 : ∀ x ∈ T1, x ∈ M ∧ d x.1 = 1 ∧ d x.2 = 3 := by
    intro x hx
    rw [hT1, mem_filter] at hx
    have := (hM.1 x hx.1).1
    exact ⟨hx.1, hx.2, by omega⟩
  have m2 : ∀ x ∈ T2, x ∈ M ∧ d x.1 = 2 ∧ d x.2 = 2 ∧ x.1 ≠ x.2 := by
    intro x hx
    rw [hT2, mem_filter] at hx
    have v := hM.1 x hx.1
    have := v.1
    have := v.2.1
    have := v.2.2
    have := no3 x hx.1
    have := hx.2
    have e : d x.1 = 2 := by omega
    exact ⟨hx.1, e, by omega, nod x hx.1 e⟩
  have zadj : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → x.1 = y.2 ∨ y.1 = x.2 := by
    intro x hx y hy hne
    have a := m2 x hx
    have b := m2 y hy
    rcases hM.2 x a.1 y b.1 hne with h | h
    · exact .inl (eqf h (by rw [a.2.1, b.2.2.1]))
    · exact .inr (eqf h (by rw [b.2.1, a.2.2.1]))
  have zne : ∀ x ∈ T2, x.1 ≠ x.2 := fun x hx => (m2 x hx).2.2.2
  have z3 : T2.card ≤ 3 := (edges T2 (fun x => x.1) (fun x => x.2) zne zadj).1
  have split1 := card_filter_add_card_filter_not (s := T1) (fun x => x.1 ≤ x.2)
  rw [← split]
  by_cases full : ∃ H0 : W, d H0 = 3 ∧ ∀ p : W, d p = 1 → p ≤ H0 → (p, H0) ∈ M
  · exact caseFull hM m1 m2 z3 full
  by_cases line : ∃ H p p' : W, d H = 3 ∧ (p, H) ∈ M ∧ (p', H) ∈ M ∧ p ≤ H ∧ p' ≤ H ∧
      d p = 1 ∧ d p' = 1 ∧ p ≠ p'
  · exact caseLine hM hmax m1 m2 z3 full line
  exact casePoint hM hmax m1 z3 line

/-- A family of subspace pairs that are pairwise adjacent has at most `3 q ^ 2 + 2 q + 6`
members. -/
theorem model (T : Finset (W × W)) (hT : IsCl T) : T.card ≤ 3 * q ^ 2 + 2 * q + 6 := by
  obtain ⟨M, hM, hmaxc⟩ := exists_max_image (univ.filter fun T : Finset (W × W) => IsCl T) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [IsCl]⟩⟩
  rw [mem_filter] at hM
  replace hM := hM.2
  refine le_trans (hmaxc T (mem_filter.2 ⟨mem_univ _, hT⟩)) ?_
  have hmax : ∀ r, Valid r → (∀ y ∈ M, y ≠ r → Adj r y) → r ∈ M := by
    intro r hr h
    by_contra hn
    have cl : IsCl (insert r M) := by
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · rcases mem_insert.1 hx with rfl | hx
        · exact hr
        · exact hM.1 x hx
      rcases mem_insert.1 hx with ex | hx' <;> rcases mem_insert.1 hy with ey | hy'
      · exact absurd (ex.trans ey.symm) hxy
      · rw [ex]
        exact h y hy' fun e => hxy (ex.trans e.symm)
      · rw [ey]
        exact (h x hx' fun e => hxy (e.trans ey.symm)).symm'
      · exact hM.2 x hx' y hy' hxy
    have := hmaxc _ (mem_filter.2 ⟨mem_univ _, cl⟩)
    rw [card_insert_of_notMem hn] at this
    omega
  by_cases c3 : ∃ x ∈ M, d x.1 = 3
  · obtain ⟨z, hz, h3⟩ := c3
    exact case3 hM hz h3
  push Not at c3
  by_cases cd : ∃ x ∈ M, d x.1 = 2 ∧ x.1 = x.2
  · obtain ⟨z, hz, h2, e⟩ := cd
    refine caseDiag hM c3 (L0 := z.1) ?_ h2
    have : (z.1, z.1) = z := Prod.ext rfl e
    rwa [this]
  push Not at cd
  exact caseNondiag hM hmax c3 cd

end ZdgMat4
