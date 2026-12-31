import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A weighted bound for pairwise non-opposite point-line pairs

In a finite incidence structure in which two points lie on at most one common line, lines have at
most `q + 1` points and points lie on at most `q + 1` lines, consider a family of point-line pairs
such that for any two members the point of one lies on the line of the other.  Giving flags the
weight `w ≥ 1` and antiflags the weight `1`, the total weight is at most `(2 q + 1) w + 3`, even
with one extra element adjacent to everything in a suitable sense.
-/

namespace ZdgInc

open Finset

variable {α : Type*} [DecidableEq α]

/-- In a semi-complete digraph there are at least `n (n - 1) / 2` arcs. -/
theorem arcs (T : Finset α) (r : α → α → Prop) [DecidableRel r]
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r x y ∨ r y x) :
    T.card * (T.card - 1) ≤ 2 * ∑ x ∈ T, (T.filter fun y => y ≠ x ∧ r x y).card := by
  have h1 : ∀ x ∈ T, T.card - 1 ≤ (T.filter fun y => y ≠ x ∧ r x y).card
      + (T.filter fun y => x ≠ y ∧ r y x).card := by
    intro x hx
    rw [← card_erase_of_mem hx]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro y hy
    obtain ⟨hyx, hy⟩ := mem_erase.1 hy
    rcases h x hx y hy (Ne.symm hyx) with h' | h'
    · exact mem_union_left _ (mem_filter.2 ⟨hy, hyx, h'⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hy, Ne.symm hyx, h'⟩)
  have h2 : ∑ x ∈ T, (T.filter fun y => x ≠ y ∧ r y x).card
      = ∑ x ∈ T, (T.filter fun y => y ≠ x ∧ r x y).card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := T) (t := T) (fun a b => b ≠ a ∧ r a b)).symm
  have h3 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, sum_add_distrib, h2] at h3
  omega

/-- A semi-complete digraph with out-degrees at most `d` has at most `2 d + 1` vertices. -/
theorem tour (T : Finset α) (r : α → α → Prop) [DecidableRel r] (d : ℕ)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r x y ∨ r y x)
    (hd : ∀ x ∈ T, (T.filter fun y => y ≠ x ∧ r x y).card ≤ d) : T.card ≤ 2 * d + 1 := by
  have h1 := arcs T r h
  have h2 := sum_le_sum hd
  rw [sum_const, smul_eq_mul] at h2
  by_contra hc
  have h3 : T.card * (2 * d + 1) ≤ T.card * (T.card - 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : T.card * (2 * d + 1) = 2 * (T.card * d) + T.card := by ring
  omega

theorem tour_one (T : Finset α) (r : α → α → Prop) [DecidableRel r]
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r x y ∨ r y x)
    (hd : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, r x y → r x z → y = z) : T.card ≤ 3 := by
  refine tour T r 1 h fun x hx => card_le_one.2 fun y hy z hz => ?_
  rw [mem_filter] at hy hz
  exact hd x hx y hy.1 z hz.1 hy.2.2 hz.2.2

variable {P L : Type*} [DecidableEq P] [DecidableEq L]

/-- The incidence axioms. -/
structure Plane (I : P → L → Prop) (q : ℕ) : Prop where
  uniq : ∀ p p' l l', I p l → I p' l → I p l' → I p' l' → p = p' ∨ l = l'
  line : ∀ l (s : Finset P), (∀ p ∈ s, I p l) → s.card ≤ q + 1
  point : ∀ p (s : Finset L), (∀ l ∈ s, I p l) → s.card ≤ q + 1

theorem Plane.dual {I : P → L → Prop} {q : ℕ} (h : Plane I q) : Plane (fun l p => I p l) q where
  uniq l l' p p' h1 h2 h3 h4 := (h.uniq p p' l l' h1 h3 h2 h4).symm
  line := h.point
  point := h.line

/-- A clique of flags `F` and antiflags `N`, with at most one further element `Z`. -/
structure Cfg (I : P → L → Prop) (F N : Finset (P × L)) (Z : Finset (L × P)) : Prop where
  flag : ∀ x ∈ F, I x.1 x.2
  anti : ∀ x ∈ N, ¬I x.1 x.2
  adj : ∀ x ∈ F ∪ N, ∀ y ∈ F ∪ N, x ≠ y → I x.1 y.2 ∨ I y.1 x.2
  one : Z.card ≤ 1
  zadj : ∀ z ∈ Z, ∀ x ∈ F ∪ N, x.2 = z.1 ∨ x.1 = z.2

variable {I : P → L → Prop} [∀ p l, Decidable (I p l)] {q : ℕ}
  {F N : Finset (P × L)} {Z : Finset (L × P)}

theorem Cfg.anti_fst (c : Cfg I F N Z) {x y} (hx : x ∈ N) (hy : y ∈ N) (h : x.1 = y.1) :
    x = y := by
  by_contra hne
  rcases c.adj x (mem_union_right _ hx) y (mem_union_right _ hy) hne with h' | h'
  · exact c.anti y hy (h ▸ h')
  · exact c.anti x hx (h.symm ▸ h')

theorem Cfg.anti_snd (c : Cfg I F N Z) {x y} (hx : x ∈ N) (hy : y ∈ N) (h : x.2 = y.2) :
    x = y := by
  by_contra hne
  rcases c.adj x (mem_union_right _ hx) y (mem_union_right _ hy) hne with h' | h'
  · exact c.anti x hx (h.symm ▸ h')
  · exact c.anti y hy (h ▸ h')

/-- Two distinct flags through a common point. -/
theorem star (hI : Plane I q) (c : Cfg I F N Z) (hq : 2 ≤ q) (w : ℕ) (hw : 1 ≤ w)
    {x y : P × L} (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y) (h1 : x.1 = y.1) :
    F.card ≤ 2 * q + 1 ∧ w * F.card + N.card + Z.card ≤ (2 * q + 1) * w + 3 := by
  obtain ⟨p, hp⟩ : ∃ p, x.1 = p := ⟨_, rfl⟩
  have hyp : y.1 = p := h1 ▸ hp
  have hl : x.2 ≠ y.2 := fun h => hxy (Prod.ext h1 h)
  have hpx : I p x.2 := hp ▸ c.flag x hx
  have hpy : I p y.2 := hyp ▸ c.flag y hy
  have key : ∀ a ∈ F ∪ N, I p a.2 ∨ a.1 = p := by
    intro a ha
    by_cases h : I p a.2
    · exact .inl h
    refine .inr ?_
    by_cases hax : a = x
    · rw [hax, hp]
    by_cases hay : a = y
    · rw [hay, hyp]
    have e1 : I a.1 x.2 := (c.adj a ha x (mem_union_left _ hx) hax).resolve_right (hp ▸ h)
    have e2 : I a.1 y.2 := (c.adj a ha y (mem_union_left _ hy) hay).resolve_right (hyp ▸ h)
    exact (hI.uniq a.1 p x.2 y.2 e1 hpx e2 hpy).resolve_right hl
  have hN := card_filter_add_card_filter_not (s := N) (fun a => a.1 = p)
  have hF := card_filter_add_card_filter_not (s := F) (fun a => a.1 = p)
  have hX : (N.filter fun a => a.1 = p).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    rw [mem_filter] at ha hb
    exact c.anti_fst ha.1 hb.1 (ha.2.trans hb.2.symm)
  have hG : ∀ a ∈ N.filter (fun a => ¬a.1 = p), a ∈ N ∧ a.1 ≠ p ∧ I p a.2 := by
    intro a ha
    rw [mem_filter] at ha
    exact ⟨ha.1, ha.2, (key a (mem_union_right _ ha.1)).resolve_right ha.2⟩
  have hG3 : (N.filter fun a => ¬a.1 = p).card ≤ 3 := by
    refine tour_one _ (fun u v => I u.1 v.2) (fun u hu v hv huv => ?_)
      (fun u hu v hv v' hv' h h' => ?_)
    · exact c.adj u (mem_union_right _ (hG u hu).1) v (mem_union_right _ (hG v hv).1) huv
    · have e := hI.uniq p u.1 v.2 v'.2 (hG v hv).2.2 h (hG v' hv').2.2 h'
      exact c.anti_snd (hG v hv).1 (hG v' hv').1 (e.resolve_left (Ne.symm (hG u hu).2.1))
  have hF0 : (F.filter fun a => a.1 = p).card ≤ q + 1 := by
    rw [← card_image_of_injOn (f := Prod.snd)]
    · refine hI.point p _ fun l hl => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
      rw [mem_filter] at ha
      exact ha.2 ▸ c.flag a ha.1
    · intro a ha b hb h
      rw [mem_coe, mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) h
  have hF1 : ∀ a ∈ F.filter (fun a => ¬a.1 = p), a ∈ F ∧ a.1 ≠ p ∧ I p a.2 := by
    intro a ha
    rw [mem_filter] at ha
    exact ⟨ha.1, ha.2, (key a (mem_union_left _ ha.1)).resolve_right ha.2⟩
  have hsame : ∀ f ∈ F.filter (fun a => ¬a.1 = p), ∀ g ∈ F.filter (fun a => ¬a.1 = p),
      f.2 = g.2 := by
    intro f hf g hg
    obtain ⟨hfF, hfp, hf2⟩ := hF1 f hf
    obtain ⟨hgF, hgp, hg2⟩ := hF1 g hg
    by_cases hfg : f = g
    · rw [hfg]
    rcases c.adj f (mem_union_left _ hfF) g (mem_union_left _ hgF) hfg with h | h
    · exact (hI.uniq p f.1 f.2 g.2 hf2 (c.flag f hfF) hg2 h).resolve_left (Ne.symm hfp)
    · exact ((hI.uniq p g.1 g.2 f.2 hg2 (c.flag g hgF) hf2 h).resolve_left (Ne.symm hgp)).symm
  have hF1q : (F.filter fun a => ¬a.1 = p).card ≤ q := by
    rcases (F.filter fun a => ¬a.1 = p).eq_empty_or_nonempty with he | ⟨f, hf⟩
    · rw [he]; simp
    have hinj : Set.InjOn Prod.fst (F.filter fun a => ¬a.1 = p : Set (P × L)) :=
      fun a ha b hb h => Prod.ext h (hsame a ha b hb)
    have hnm : p ∉ (F.filter fun a => ¬a.1 = p).image Prod.fst := by
      intro h
      obtain ⟨a, ha, h⟩ := mem_image.1 h
      exact (hF1 a ha).2.1 h
    have := hI.line f.2 (insert p ((F.filter fun a => ¬a.1 = p).image Prod.fst)) fun r hr => by
      rcases mem_insert.1 hr with rfl | hr
      · exact (hF1 f hf).2.2
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
      exact hsame a ha f hf ▸ c.flag a (hF1 a ha).1
    rw [card_insert_of_notMem hnm, card_image_of_injOn hinj] at this
    omega
  have hz2 : ∀ z ∈ Z, z.2 = p := by
    intro z hz
    by_contra h
    have e1 := (c.zadj z hz x (mem_union_left _ hx)).resolve_right (fun e => h (e.symm.trans hp))
    have e2 := (c.zadj z hz y (mem_union_left _ hy)).resolve_right (fun e => h (e.symm.trans hyp))
    exact hl (e1.trans e2.symm)
  have hGz : ∀ z ∈ Z, ∀ a ∈ N.filter (fun a => ¬a.1 = p), a.2 = z.1 := by
    intro z hz a ha
    refine (c.zadj z hz a (mem_union_right _ (hG a ha).1)).resolve_right fun e => ?_
    exact (hG a ha).2.1 (e.trans (hz2 z hz))
  have hFq : F.card ≤ 2 * q + 1 := by omega
  refine ⟨hFq, ?_⟩
  have hZ := c.one
  rcases (F.filter fun a => ¬a.1 = p).eq_empty_or_nonempty with he | ⟨f, hf⟩
  · have hFle : F.card ≤ q + 1 := by
      rw [he, card_empty] at hF
      omega
    have hNZ : N.card + Z.card ≤ 4 := by
      rcases Z.eq_empty_or_nonempty with hZe | ⟨z, hz⟩
      · rw [hZe, card_empty]; omega
      have : (N.filter fun a => ¬a.1 = p).card ≤ 1 := card_le_one.2 fun a ha b hb =>
        c.anti_snd (hG a ha).1 (hG b hb).1 ((hGz z hz a ha).trans (hGz z hz b hb).symm)
      omega
    have h3 : w * F.card ≤ w * (q + 1) := Nat.mul_le_mul_left _ hFle
    nlinarith
  obtain ⟨hfF, hfp, hf2⟩ := hF1 f hf
  have hGf : ∀ a ∈ N.filter (fun a => ¬a.1 = p), a.2 ≠ f.2 → I a.1 f.2 := by
    intro a ha hne
    have haf : a ≠ f := fun h => c.anti a (hG a ha).1 (h ▸ c.flag f hfF)
    rcases c.adj a (mem_union_right _ (hG a ha).1) f (mem_union_left _ hfF) haf with h | h
    · exact h
    · exact absurd ((hI.uniq p f.1 a.2 f.2 (hG a ha).2.2 h hf2 (c.flag f hfF)).resolve_left
        (Ne.symm hfp)) hne
  have hsplit := card_filter_add_card_filter_not
    (s := N.filter fun a => ¬a.1 = p) (fun a => a.2 = f.2)
  have hGm : ((N.filter fun a => ¬a.1 = p).filter fun a => a.2 = f.2).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => by
      rw [mem_filter] at ha hb
      exact c.anti_snd (hG a ha.1).1 (hG b hb.1).1 (ha.2.trans hb.2.symm)
  have hGa : ((N.filter fun a => ¬a.1 = p).filter fun a => ¬a.2 = f.2).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => by
      rw [mem_filter] at ha hb
      by_contra hab
      rcases c.adj a (mem_union_right _ (hG a ha.1).1) b (mem_union_right _ (hG b hb.1).1) hab
        with h | h
      · exact hb.2 ((hI.uniq p a.1 b.2 f.2 (hG b hb.1).2.2 h hf2 (hGf a ha.1 ha.2)).resolve_left
          (Ne.symm (hG a ha.1).2.1))
      · exact ha.2 ((hI.uniq p b.1 a.2 f.2 (hG a ha.1).2.2 h hf2 (hGf b hb.1 hb.2)).resolve_left
          (Ne.symm (hG b hb.1).2.1))
  have hNZ : N.card + Z.card ≤ 3 := by
    rcases Z.eq_empty_or_nonempty with hZe | ⟨z, hz⟩
    · rw [hZe, card_empty]; omega
    have hzf : f.2 = z.1 := (c.zadj z hz f (mem_union_left _ hfF)).resolve_right
      (fun e => hfp (e.trans (hz2 z hz)))
    have : (N.filter fun a => ¬a.1 = p).card ≤ 1 := card_le_one.2 fun a ha b hb =>
      c.anti_snd (hG a ha).1 (hG b hb).1 ((hGz z hz a ha).trans (hGz z hz b hb).symm)
    omega
  have h3 : w * F.card ≤ w * (2 * q + 1) := Nat.mul_le_mul_left _ hFq
  nlinarith

/-- Flags with pairwise distinct points and lines are at most `2 q - 1`. -/
theorem general (hI : Plane I q) (c : Cfg I F N Z) (hq : 2 ≤ q)
    (i1 : ∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x = y) (i2 : ∀ x ∈ F, ∀ y ∈ F, x.2 = y.2 → x = y) :
    F.card + 1 ≤ 2 * q := by
  let out : P × L → ℕ := fun u => (F.filter fun v => v ≠ u ∧ I v.1 u.2).card
  let full : P × L → Finset P := fun u => (F.filter fun v => I v.1 u.2).image Prod.fst
  have hadj : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → I v.1 u.2 ∨ I u.1 v.2 := fun u hu v hv h =>
    (c.adj u (mem_union_left _ hu) v (mem_union_left _ hv) h).symm
  have hfull : ∀ u ∈ F, (full u).card = out u + 1 := by
    intro u hu
    have e : (F.filter fun v => I v.1 u.2) = insert u (F.filter fun v => v ≠ u ∧ I v.1 u.2) := by
      ext v
      rw [mem_insert, mem_filter, mem_filter]
      constructor
      · intro h
        by_cases hv : v = u
        · exact .inl hv
        · exact .inr ⟨h.1, hv, h.2⟩
      · rintro (rfl | h)
        · exact ⟨hu, c.flag v hu⟩
        · exact ⟨h.1, h.2.2⟩
    show ((F.filter fun v => I v.1 u.2).image Prod.fst).card = _
    rw [card_image_of_injOn, e, card_insert_of_notMem]
    · simp
    · intro a ha b hb h
      exact i1 a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 h
  have hline : ∀ u, ∀ p ∈ full u, I p u.2 := by
    intro u p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    exact (mem_filter.1 ha).2
  have hout : ∀ u ∈ F, out u ≤ q := by
    intro u hu
    have := hI.line u.2 (full u) (hline u)
    rw [hfull u hu] at this
    omega
  have h1 : F.card ≤ 2 * q + 1 := tour F (fun u v => I v.1 u.2) q hadj hout
  by_contra hc
  have harcs : F.card * (F.card - 1) ≤ 2 * ∑ u ∈ F, out u :=
    arcs F (fun u v => I v.1 u.2) hadj
  have hinter : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → (full u ∩ full v).card ≤ 1 := by
    intro u hu v hv huv
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_inter] at ha hb
    exact (hI.uniq a b u.2 v.2 (hline u a ha.1) (hline u b hb.1) (hline v a ha.2)
      (hline v b hb.2)).resolve_right fun h => huv (i2 u hu v hv h)
  have hsub : ∀ u, full u ⊆ F.image Prod.fst := fun u =>
    image_subset_image (filter_subset _ _)
  have himg : (F.image Prod.fst).card ≤ F.card := card_image_le
  have htwo : 1 < (F.filter fun u => out u = q).card := by
    by_contra h
    have h2 : ∑ u ∈ F, out u ≤ ∑ u ∈ F, ((q - 1) + if out u = q then 1 else 0) := by
      refine sum_le_sum fun u hu => ?_
      have := hout u hu
      split <;> omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at h2
    have h3 : F.card * (2 * (q - 1) + 1) ≤ F.card * (F.card - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : F.card * (2 * (q - 1) + 1) = 2 * (F.card * (q - 1)) + F.card := by ring
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 htwo
  rw [mem_filter] at ha hb
  have hn : F.card = 2 * q + 1 := by
    have h2 := card_le_card (union_subset (hsub a) (hsub b))
    have h3 := card_union_add_card_inter (full a) (full b)
    have h4 := hinter a ha.1 b hb.1 hab
    rw [hfull a ha.1, hfull b hb.1, ha.2, hb.2] at h3
    omega
  have hall : ∀ u ∈ F, out u = q := by
    intro u hu
    by_contra h
    have h2 : ∑ u ∈ F, out u < ∑ _u ∈ F, q :=
      sum_lt_sum hout ⟨u, hu, lt_of_le_of_ne (hout u hu) h⟩
    rw [sum_const, smul_eq_mul] at h2
    have h3 : F.card * (F.card - 1) = 2 * (F.card * q) := by
      rw [show F.card - 1 = 2 * q by omega]; ring
    omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (show 2 < F.card by omega)
  have h2 := card_le_card (union_subset (union_subset (hsub x) (hsub y)) (hsub z))
  have h3 := card_union_add_card_inter (full x) (full y)
  have h4 := card_union_add_card_inter (full x ∪ full y) (full z)
  have h5 := hinter x hx y hy hxy
  have h6 := hinter x hx z hz hxz
  have h7 := hinter y hy z hz hyz
  have h8 : ((full x ∪ full y) ∩ full z).card ≤ 2 := by
    rw [union_inter_distrib_right]
    exact le_trans (card_union_le _ _) (by omega)
  rw [hfull x hx, hfull y hy, hall x hx, hall y hy] at h3
  rw [hfull z hz, hall z hz] at h4
  omega

/-- The case of flags with pairwise distinct points and lines. -/
theorem spread (hI : Plane I q) (c : Cfg I F N Z) (hq : 2 ≤ q) (w : ℕ) (hw : 1 ≤ w)
    (i1 : ∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x = y) (i2 : ∀ x ∈ F, ∀ y ∈ F, x.2 = y.2 → x = y) :
    F.card ≤ 2 * q + 1 ∧ w * F.card + N.card + Z.card ≤ (2 * q + 1) * w + 3 := by
  have hFq := general hI c hq i1 i2
  refine ⟨by omega, ?_⟩
  have hZ := c.one
  have hNadj : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → I u.1 v.2 ∨ I v.1 u.2 := fun u hu v hv h =>
    c.adj u (mem_union_right _ hu) v (mem_union_right _ hv) h
  rcases Nat.lt_or_ge F.card 2 with hlt | hge
  · rcases F.eq_empty_or_nonempty with he | ⟨f, hf⟩
    · have : N.card ≤ 2 * (q + 1) + 1 := by
        refine tour N (fun u v => I v.1 u.2) (q + 1) (fun u hu v hv h => (hNadj u hu v hv h).symm)
          fun u hu => ?_
        rw [← card_image_of_injOn (f := Prod.fst)]
        · refine hI.line u.2 _ fun p hp => ?_
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
          exact (mem_filter.1 ha).2.2
        · intro a ha b hb h
          exact c.anti_fst (mem_filter.1 ha).1 (mem_filter.1 hb).1 h
      rw [he, card_empty]
      nlinarith
    have hF1 : F.card = 1 := by
      have := card_pos.2 ⟨f, hf⟩
      omega
    have key : ∀ a ∈ N, I a.1 f.2 ∨ I f.1 a.2 := fun a ha =>
      c.adj a (mem_union_right _ ha) f (mem_union_left _ hf)
        fun h => c.anti a ha (h ▸ c.flag f hf)
    have hsplit := card_filter_add_card_filter_not (s := N) (fun a => I f.1 a.2)
    have h1 : (N.filter fun a => I f.1 a.2).card ≤ 3 := by
      refine tour_one _ (fun u v => I u.1 v.2) (fun u hu v hv h =>
        hNadj u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 h) fun u hu v hv v' hv' h h' => ?_
      rw [mem_filter] at hu hv hv'
      have e := hI.uniq f.1 u.1 v.2 v'.2 hv.2 h hv'.2 h'
      refine c.anti_snd hv.1 hv'.1 (e.resolve_left fun h => c.anti u hu.1 (h ▸ hu.2))
    have h2 : (N.filter fun a => ¬I f.1 a.2).card ≤ 3 := by
      refine tour_one _ (fun u v => I v.1 u.2) (fun u hu v hv h =>
        (hNadj u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 h).symm) fun u hu v hv v' hv' h h' => ?_
      rw [mem_filter] at hu hv hv'
      have e := hI.uniq v.1 v'.1 u.2 f.2 h h' ((key v hv.1).resolve_right hv.2)
        ((key v' hv'.1).resolve_right hv'.2)
      exact c.anti_fst hv.1 hv'.1 (e.resolve_right fun h => hu.2 (h.symm ▸ c.flag f hf))
    rw [hF1]
    nlinarith
  obtain ⟨g1, hg1, g2, hg2, h12⟩ := one_lt_card.1 (show 1 < F.card by omega)
  obtain ⟨f1, hf1, f2, hf2, hne, h⟩ : ∃ f1 ∈ F, ∃ f2 ∈ F, f1 ≠ f2 ∧ I f1.1 f2.2 := by
    rcases c.adj g1 (mem_union_left _ hg1) g2 (mem_union_left _ hg2) h12 with h | h
    · exact ⟨g1, hg1, g2, hg2, h12, h⟩
    · exact ⟨g2, hg2, g1, hg1, h12.symm, h⟩
  have hp : f1.1 ≠ f2.1 := fun e => hne (i1 f1 hf1 f2 hf2 e)
  have hl : f1.2 ≠ f2.2 := fun e => hne (i2 f1 hf1 f2 hf2 e)
  have e11 := c.flag f1 hf1
  have e22 := c.flag f2 hf2
  have key : ∀ f ∈ F, ∀ a ∈ N, I a.1 f.2 ∨ I f.1 a.2 := fun f hf a ha =>
    c.adj a (mem_union_right _ ha) f (mem_union_left _ hf) fun h => c.anti a ha (h ▸ c.flag f hf)
  have s0 := card_filter_add_card_filter_not (s := N) (fun a => I f1.1 a.2)
  have s1 := card_filter_add_card_filter_not (s := N.filter fun a => I f1.1 a.2)
    (fun a => I f2.1 a.2)
  have s2 := card_filter_add_card_filter_not (s := N.filter fun a => ¬I f1.1 a.2)
    (fun a => I f2.1 a.2)
  have hA : ((N.filter fun a => I f1.1 a.2).filter fun a => I f2.1 a.2).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter] at ha hb
    have ea := (hI.uniq f1.1 f2.1 a.2 f2.2 ha.1.2 ha.2 h e22).resolve_left hp
    have eb := (hI.uniq f1.1 f2.1 b.2 f2.2 hb.1.2 hb.2 h e22).resolve_left hp
    exact c.anti_snd ha.1.1 hb.1.1 (ea.trans eb.symm)
  have hB : ((N.filter fun a => I f1.1 a.2).filter fun a => ¬I f2.1 a.2).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter] at ha hb
    by_contra hab
    have aux : ∀ u v : P × L, u ∈ N → v ∈ N → I f1.1 u.2 → ¬I f2.1 u.2 → I f1.1 v.2 →
        ¬I f2.1 v.2 → I u.1 v.2 → False := by
      intro u v hu _ u1 u2 v1 v2 huv
      have eu : I u.1 f2.2 := (key f2 hf2 u hu).resolve_right u2
      rcases hI.uniq f1.1 u.1 v.2 f2.2 v1 huv h eu with e | e
      · exact c.anti u hu (e ▸ u1)
      · exact v2 (e.symm ▸ e22)
    rcases hNadj a ha.1.1 b hb.1.1 hab with h' | h'
    · exact aux a b ha.1.1 hb.1.1 ha.1.2 ha.2 hb.1.2 hb.2 h'
    · exact aux b a hb.1.1 ha.1.1 hb.1.2 hb.2 ha.1.2 ha.2 h'
  have hC : ((N.filter fun a => ¬I f1.1 a.2).filter fun a => I f2.1 a.2).card ≤ 3 := by
    refine tour_one _ (fun u v => I u.1 v.2) (fun u hu v hv h => ?_)
      fun u hu v hv v' hv' k k' => ?_
    · simp only [mem_filter] at hu hv
      exact hNadj u hu.1.1 v hv.1.1 h
    simp only [mem_filter] at hu hv hv'
    have e := hI.uniq f2.1 u.1 v.2 v'.2 hv.2 k hv'.2 k'
    exact c.anti_snd hv.1.1 hv'.1.1 (e.resolve_left fun h => c.anti u hu.1.1 (h ▸ hu.2))
  have hD1 : ∀ a ∈ (N.filter fun a => ¬I f1.1 a.2).filter (fun a => ¬I f2.1 a.2),
      a ∈ N ∧ a.1 = f1.1 := by
    intro a ha
    simp only [mem_filter] at ha
    have a1 : I a.1 f1.2 := (key f1 hf1 a ha.1.1).resolve_right ha.1.2
    have a2 : I a.1 f2.2 := (key f2 hf2 a ha.1.1).resolve_right ha.2
    exact ⟨ha.1.1, (hI.uniq a.1 f1.1 f1.2 f2.2 a1 e11 a2 h).resolve_right hl⟩
  have hD : ((N.filter fun a => ¬I f1.1 a.2).filter fun a => ¬I f2.1 a.2).card ≤ 1 :=
    card_le_one.2 fun a ha b hb =>
      c.anti_fst (hD1 a ha).1 (hD1 b hb).1 ((hD1 a ha).2.trans (hD1 b hb).2.symm)
  have hCD : ((N.filter fun a => ¬I f1.1 a.2).filter fun a => I f2.1 a.2).card
      + ((N.filter fun a => ¬I f1.1 a.2).filter fun a => ¬I f2.1 a.2).card ≤ 3 := by
    rcases ((N.filter fun a => ¬I f1.1 a.2).filter fun a => ¬I f2.1 a.2).eq_empty_or_nonempty
      with he | ⟨d, hd⟩
    · rw [he, card_empty]; exact hC
    have : ((N.filter fun a => ¬I f1.1 a.2).filter fun a => I f2.1 a.2).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨hdN, hd1⟩ := hD1 d hd
      have on : ∀ u ∈ (N.filter fun a => ¬I f1.1 a.2).filter (fun a => I f2.1 a.2),
          u ∈ N ∧ I u.1 d.2 ∧ I u.1 f1.2 := by
        intro u hu
        simp only [mem_filter] at hu
        have hud : u ≠ d := by
          intro e
          simp only [mem_filter] at hd
          exact hd.2 (e ▸ hu.2)
        refine ⟨hu.1.1, (hNadj u hu.1.1 d hdN hud).resolve_right ?_,
          (key f1 hf1 u hu.1.1).resolve_right hu.1.2⟩
        rw [hd1]; exact hu.1.2
      obtain ⟨aN, a1, a2⟩ := on a ha
      obtain ⟨bN, b1, b2⟩ := on b hb
      exact c.anti_fst aN bN ((hI.uniq a.1 b.1 d.2 f1.2 a1 b1 a2 b2).resolve_right
        fun e => c.anti d hdN (by rw [hd1, e]; exact e11))
    omega
  have hN : N.card ≤ 5 := by omega
  rcases Nat.lt_or_ge F.card 3 with h3 | h3
  · have hF2 : F.card = 2 := by omega
    rw [hF2]
    nlinarith
  have hZe : Z = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨x, hx, y, hy, v, hv, hxy, hxv, hyv⟩ := two_lt_card.1 (show 2 < F.card by omega)
    have zx := c.zadj z hz x (mem_union_left _ hx)
    have zy := c.zadj z hz y (mem_union_left _ hy)
    have zv := c.zadj z hz v (mem_union_left _ hv)
    rcases zx with a | a <;> rcases zy with b | b <;> rcases zv with d | d
    all_goals first
      | exact hxy (i2 x hx y hy (a.trans b.symm))
      | exact hxy (i1 x hx y hy (a.trans b.symm))
      | exact hxv (i2 x hx v hv (a.trans d.symm))
      | exact hxv (i1 x hx v hv (a.trans d.symm))
      | exact hyv (i2 y hy v hv (b.trans d.symm))
      | exact hyv (i1 y hy v hv (b.trans d.symm))
  rw [hZe, card_empty]
  have h4 : w * F.card + w ≤ w * (2 * q) := by
    have := Nat.mul_le_mul_left w hFq
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  nlinarith

/-- The weighted bound. -/
theorem bound (hI : Plane I q) (c : Cfg I F N Z) (hq : 2 ≤ q) (w : ℕ) (hw : 1 ≤ w) :
    F.card ≤ 2 * q + 1 ∧ w * F.card + N.card + Z.card ≤ (2 * q + 1) * w + 3 := by
  by_cases i1 : ∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x = y
  · by_cases i2 : ∀ x ∈ F, ∀ y ∈ F, x.2 = y.2 → x = y
    · exact spread hI c hq w hw i1 i2
    push Not at i2
    obtain ⟨x, hx, y, hy, h, hxy⟩ := i2
    have mem : ∀ u ∈ F.image Prod.swap ∪ N.image Prod.swap, u.swap ∈ F ∪ N := by
      intro u hu
      rw [← image_union] at hu
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
      simpa using ha
    have c' : Cfg (fun l p => I p l) (F.image Prod.swap) (N.image Prod.swap) (Z.image Prod.swap) := by
      refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu v hv huv => ?_, ?_, fun z hz u hu => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
        exact c.flag a ha
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
        exact c.anti a ha
      · exact (c.adj _ (mem u hu) _ (mem v hv) fun e => huv (Prod.swap_injective e)).symm
      · exact le_trans card_image_le c.one
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
        exact (c.zadj a ha _ (mem u hu)).symm
    have := star hI.dual c' hq w hw (mem_image_of_mem Prod.swap hx) (mem_image_of_mem Prod.swap hy)
      (fun e => hxy (Prod.swap_injective e)) h
    rw [card_image_of_injective _ Prod.swap_injective,
      card_image_of_injective _ Prod.swap_injective,
      card_image_of_injective _ Prod.swap_injective] at this
    exact this
  push Not at i1
  obtain ⟨x, hx, y, hy, h, hxy⟩ := i1
  exact star hI c hq w hw hx hy hxy h

end ZdgInc
