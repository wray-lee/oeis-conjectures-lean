import Proofs.CdPair
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Planes in a normal abelian subgroup of order `p ^ 3`
-/

namespace CdRatio

open Subgroup
open scoped commutatorElement

section General

variable {Q : Type*} [Group Q] [Finite Q] {p : ℕ}

/-- Two subgroups of order `p` with a common nontrivial element are equal. -/
theorem zpowers_eq (hp : p.Prime) {A : Subgroup Q} (hA : Nat.card A = p) {x : Q} (hx : x ∈ A)
    (h1 : x ≠ 1) : zpowers x = A := by
  refine eq_of_le_of_card_ge (zpowers_le.2 hx) ?_
  have h2 := card_dvd_of_le (zpowers_le.2 hx)
  rw [hA, Nat.card_zpowers] at h2
  rcases (Nat.dvd_prime hp).1 h2 with h | h
  · exact absurd (orderOf_eq_one_iff.1 h) h1
  · rw [hA, Nat.card_zpowers, h]

theorem card_eq_of_lt (hp : p.Prime) {A B : Subgroup Q} (hA : Nat.card A = p)
    (hB : Nat.card B = p ^ 2) {C : Subgroup Q} (hAC : A < C) (hCB : C ≤ B) : C = B := by
  refine eq_of_le_of_card_ge hCB ?_
  have h1 := card_dvd_of_le hCB
  rw [hB] at h1
  obtain ⟨i, hi, h2⟩ := (Nat.dvd_prime_pow hp).1 h1
  have h3 : Nat.card A < Nat.card C := by
    refine lt_of_le_of_ne (card_le_of_le hAC.le) fun h => hAC.ne ?_
    exact eq_of_le_of_card_ge hAC.le h.ge
  rw [hA, h2] at h3
  interval_cases i
  · rw [pow_zero] at h3; exact absurd h3 (by have := hp.pos; omega)
  · rw [pow_one] at h3; exact absurd h3 (lt_irrefl _)
  · rw [hB, h2]

/-- The conjugate of a subgroup. -/
def cj (r : Q) (U : Subgroup Q) : Subgroup Q := U.map (MulAut.conj r).toMonoidHom

theorem mem_cj {r : Q} {U : Subgroup Q} {x : Q} (h : x ∈ U) : r * x * r⁻¹ ∈ cj r U :=
  ⟨x, h, rfl⟩

theorem card_cj (r : Q) (U : Subgroup Q) : Nat.card (cj r U) = Nat.card U :=
  card_map_of_injective (MulAut.conj r).injective

theorem cj_le {r : Q} {U N : Subgroup Q} [hN : N.Normal] (h : U ≤ N) : cj r U ≤ N := by
  rintro _ ⟨x, hx, rfl⟩
  exact hN.conj_mem x (h hx) r

/-- Two subgroups of order `p ^ 2` in a group of order `p ^ 3` meet. -/
theorem exists_mem_inf (hp : p.Prime) {N U V : Subgroup Q} (hN : Nat.card N = p ^ 3)
    (hU : Nat.card U = p ^ 2) (hV : Nat.card V = p ^ 2) (hUN : U ≤ N) (hVN : V ≤ N) :
    ∃ w ∈ U, w ∈ V ∧ w ≠ 1 := by
  by_contra h
  push Not at h
  have hd : Disjoint U V := by
    rw [disjoint_def]
    intro x hx hy
    exact h x hx hy
  have h1 := Nat.card_le_card_of_injective
    (fun g : U × V => (⟨(g.1 : Q) * g.2, N.mul_mem (hUN g.1.2) (hVN g.2.2)⟩ : N))
    (fun a b hab => mul_injective_of_disjoint hd (congrArg Subtype.val hab))
  rw [Nat.card_prod, hU, hV, hN, ← pow_add] at h1
  exact absurd ((Nat.pow_le_pow_iff_right hp.one_lt).1 h1) (by norm_num)

end General

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- The pairing with `w`, as a homomorphism on an abelian subgroup. -/
noncomputable def brHom (U : Subgroup (Qt G)) (w : Qt G) (hw : ∀ s ∈ U, ⁅w, s⁆ = 1) : U →* G where
  toFun s := br w s
  map_one' := (K w).one_mem
  map_mul' s t := br_mul (hw t t.2)

theorem brHom_ker {U : Subgroup (Qt G)} {w : Qt G} (hw : ∀ s ∈ U, ⁅w, s⁆ = 1) :
    (brHom U w hw).ker = (K w).subgroupOf U := by
  ext s; rfl

/-- Lemma 3, first step: in a plane `U` every nontrivial `w` has a partner with a given value. -/
theorem exists_partner (hp : p.Prime) {U : Subgroup (Qt G)} (hU : Nat.card U = p ^ 2)
    (hab : ∀ s ∈ U, ∀ t ∈ U, ⁅s, t⁆ = 1)
    (hK : ∀ u ∈ U, u ≠ 1 → Nat.card (U ⊓ K u : Subgroup (Qt G)) = p) {u v : Qt G} (hu : u ∈ U)
    (hv : v ∈ U) (huv : br u v ≠ 1) {w : Qt G} (hw : w ∈ U) (hw1 : w ≠ 1) :
    ∃ s ∈ U, br w s = br u v := by
  -- the range of `brHom U x` has order `p`
  have hrange : ∀ x (hx : x ∈ U), x ≠ 1 → Nat.card (brHom U x (hab x hx)).range = p := by
    intro x hx hx1
    have h1 := (brHom U x (hab x hx)).ker.card_mul_index
    rw [Subgroup.index_ker, brHom_ker, hU] at h1
    have h2 : Nat.card ((K x).subgroupOf U) = p := by
      rw [← hK x hx hx1, ← Nat.card_congr (subgroupOfEquivOfLe (inf_le_left (b := K x))).toEquiv,
        inf_comm, inf_subgroupOf_right]
    rw [h2, sq] at h1
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hu1 : u ≠ 1 := by rintro rfl; exact huv (br_comm (K v).one_mem)
  have hv1 : v ≠ 1 := by rintro rfl; exact huv (K u).one_mem
  have hvu : br v u ≠ 1 := fun h => huv (br_comm h)
  -- the common range
  have hRu : (brHom U u (hab u hu)).range = zpowers (br u v) :=
    (zpowers_eq hp (hrange u hu hu1) ⟨⟨v, hv⟩, rfl⟩ huv).symm
  have hRv : (brHom U v (hab v hv)).range = zpowers (br u v) := by
    rw [← zpowers_eq hp (hrange v hv hv1) ⟨⟨u, hu⟩, rfl⟩ hvu]
    change zpowers (br v u) = _
    rw [br_symm, zpowers_inv]
  have key : ∀ x, x ∈ U → (∃ hx : x ∈ U, (brHom U x (hab x hx)).range = zpowers (br u v)) →
      br x w ≠ 1 → ∃ s ∈ U, br w s = br u v := by
    rintro x hx ⟨hx', h1⟩ h2
    have h3 : br w x ∈ zpowers (br u v) := by
      rw [← h1, br_symm x w]
      exact inv_mem ⟨⟨w, hw⟩, rfl⟩
    have h4 : br w x ≠ 1 := fun h => h2 (br_comm h)
    have h5 : Nat.card (zpowers (br u v)) = p := by
      rw [← hRu]; exact hrange u hu hu1
    have h6 : (brHom U w (hab w hw)).range = zpowers (br u v) := by
      rw [← zpowers_eq hp (hrange w hw hw1) ⟨⟨x, hx⟩, rfl⟩ h4]
      exact zpowers_eq hp h5 h3 h4
    have h7 : br u v ∈ (brHom U w (hab w hw)).range := h6 ▸ mem_zpowers _
    obtain ⟨s, hs⟩ := h7
    exact ⟨s, s.2, hs⟩
  by_cases h1 : br u w = 1
  · refine key v hv ⟨hv, hRv⟩ fun h2 => huv ?_
    have h3 : zpowers u = U ⊓ K w :=
      zpowers_eq hp (hK w hw hw1) ⟨hu, br_comm h1⟩ hu1
    have h4 : v ∈ zpowers u := h3 ▸ (⟨hv, br_comm h2⟩ : v ∈ U ⊓ K w)
    exact (zpowers_le.2 (self_mem_K u)) h4
  · exact key u hu ⟨hu, hRu⟩ h1

/-- Lemma 3: if every nontrivial element of the abelian normal subgroup `N` of order `p ^ 3` pairs
trivially only with its powers, then all subgroups of order `p ^ 2` are invariant under
conjugation. -/
theorem plane_invariant (hp : p.Prime) {N : Subgroup (Qt G)} [N.Normal]
    (hN : Nat.card N = p ^ 3) (hab : ∀ s ∈ N, ∀ t ∈ N, ⁅s, t⁆ = 1)
    (hK : ∀ u ∈ N, u ≠ 1 → Nat.card (N ⊓ K u : Subgroup (Qt G)) = p) {U : Subgroup (Qt G)}
    (hU : Nat.card U = p ^ 2) (hUN : U ≤ N) (r : Qt G) : cj r U = U := by
  have hKz : ∀ u ∈ N, u ≠ 1 → N ⊓ K u = zpowers u := fun u hu hu1 =>
    (zpowers_eq hp (hK u hu hu1) ⟨hu, self_mem_K u⟩ hu1).symm
  have hKV : ∀ V : Subgroup (Qt G), V ≤ N → ∀ u ∈ V, u ≠ 1 →
      Nat.card (V ⊓ K u : Subgroup (Qt G)) = p := by
    intro V hV u hu hu1
    have h1 : V ⊓ K u = N ⊓ K u := by
      refine le_antisymm (inf_le_inf_right _ hV) ?_
      rw [hKz u (hV hu) hu1]
      exact zpowers_le.2 ⟨hu, self_mem_K u⟩
    rw [h1, hK u (hV hu) hu1]
  have hU2N : cj r U ≤ N := cj_le hUN
  have hU2 : Nat.card (cj r U) = p ^ 2 := by rw [card_cj, hU]
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ U, ∃ v ∈ U, br u v ≠ 1 := by
    by_contra h
    push Not at h
    obtain ⟨u, hu, -, hu1⟩ := exists_mem_inf hp hN hU hU hUN hUN
    have h1 : U ⊓ K u = U := inf_eq_left.2 fun v hv => h u hu v hv
    have h2 := hKV U hUN u hu hu1
    rw [h1, hU] at h2
    have := hp.one_lt
    nlinarith
  obtain ⟨w, hw, hw2, hw1⟩ := exists_mem_inf hp hN hU hU2 hUN hU2N
  obtain ⟨s, hs, h1⟩ := exists_partner hp hU (fun a ha b hb => hab a (hUN ha) b (hUN hb))
    (hKV U hUN) hu hv huv hw hw1
  have hc := br_conj r (hab u (hUN hu) v (hUN hv))
  obtain ⟨t, ht, h2⟩ := exists_partner hp hU2 (fun a ha b hb => hab a (hU2N ha) b (hU2N hb))
    (hKV _ hU2N) (mem_cj (r := r) hu) (mem_cj (r := r) hv) (by rw [hc]; exact huv) hw2 hw1
  rw [hc] at h2
  have hwN := hUN hw
  have h3 : s⁻¹ * t ∈ K w := by
    have h4 : br w (s * (s⁻¹ * t)) = br w s * br w (s⁻¹ * t) :=
      br_mul (hab w hwN _ (N.mul_mem (N.inv_mem (hUN hs)) (hU2N ht)))
    rw [mul_inv_cancel_left, h2, h1] at h4
    exact (mul_eq_left.1 h4.symm)
  have h4 : s⁻¹ * t ∈ zpowers w := by
    rw [← hKz w hwN hw1]
    exact ⟨N.mul_mem (N.inv_mem (hUN hs)) (hU2N ht), h3⟩
  have h5 : t ∈ U := by
    have h6 := U.mul_mem hs ((zpowers_le.2 hw) h4)
    rwa [mul_inv_cancel_left] at h6
  have h6 : t ∉ zpowers w := fun h => by
    have : t ∈ K w := (zpowers_le.2 (self_mem_K w)) h
    exact huv (h2 ▸ this)
  have h7 : zpowers w < U ⊓ cj r U := by
    refine lt_of_le_of_ne (zpowers_le.2 ⟨hw, hw2⟩) fun h => h6 ?_
    rw [h]; exact ⟨h5, ht⟩
  have h8 : Nat.card (zpowers w) = p := by rw [← hKz w hwN hw1, hK w hwN hw1]
  exact (card_eq_of_lt hp h8 hU2 h7 inf_le_right).symm.trans
    (card_eq_of_lt hp h8 hU h7 inf_le_left)

end CdRatio
