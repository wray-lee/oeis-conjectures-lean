import Proofs.CdPlane
import Proofs.CdSyl

/-!
# Part (b), necessity, for `p < q`
-/

namespace CdRatio

open Subgroup
open scoped commutatorElement

/-- An invariant nontrivial subgroup of `N` is `N`, if `q` divides neither `p - 1` nor
`p ^ 2 - 1`. -/
theorem inv_eq {Q : Type*} [Group Q] [Finite Q] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hord : ∀ x : Q, orderOf x ≠ p * q) {r : Q} (hr : orderOf r = q)
    {N S : Subgroup Q} (hN : Nat.card N = p ^ 3) (hSN : S ≤ N) (hS : ∀ s ∈ S, r * s * r⁻¹ ∈ S)
    (h1 : ¬ q ∣ p - 1) (h2 : ¬ q ∣ p ^ 2 - 1) (hb : S ≠ ⊥) : S = N := by
  obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow hp).1 (hN ▸ card_dvd_of_le hSN)
  have h3 := card_modEq_one hp hq hpq hord hr S hS (IsPGroup.of_card hc)
  rw [hc] at h3
  have h4 : q ∣ p ^ i - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 h3.symm
  interval_cases i
  · exact absurd (Subgroup.card_eq_one.1 (by simpa using hc)) hb
  · exact absurd (by simpa using h4) h1
  · exact absurd h4 h2
  · exact eq_of_le_of_card_ge hSN (by rw [hN, hc])

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

/-- If `E = N ⊓ K u` has order `p ^ 2`, then any two elements of `E` pair trivially. -/
theorem pair_trivial (hp : p.Prime) {E : Subgroup (Qt G)} (hE : Nat.card E = p ^ 2) {u : Qt G}
    (hu : u ∈ E) (hu1 : u ≠ 1) (hEu : ∀ e ∈ E, e ∈ K u) : ∀ w ∈ E, ∀ e ∈ E, e ∈ K w := by
  intro w hw
  by_cases h : w ∈ zpowers u
  · intro e he
    exact mem_K_symm.1 ((zpowers_le.2 (mem_K_symm.1 (hEu e he))) h)
  · have h1 : zpowers u ≤ E ⊓ K w := zpowers_le.2 ⟨hu, mem_K_symm.1 (hEu w hw)⟩
    obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow hp).1
      (hE ▸ card_dvd_of_le (inf_le_left : E ⊓ K w ≤ E))
    have h2 : i ≠ 0 := by
      rintro rfl
      have h3 : E ⊓ K w = ⊥ := Subgroup.card_eq_one.1 (by simpa using hc)
      have h4 := h1 (mem_zpowers u)
      rw [h3, mem_bot] at h4
      exact hu1 h4
    have h3 : i ≠ 1 := by
      rintro rfl
      rw [pow_one] at hc
      have h4 := zpowers_eq hp hc (h1 (mem_zpowers u)) hu1
      exact h (h4 ▸ (⟨hw, self_mem_K w⟩ : w ∈ E ⊓ K w))
    have h4 : i = 2 := by omega
    have h5 : E ⊓ K w = E := eq_of_le_of_card_ge inf_le_left (by rw [hc, hE, h4])
    intro e he
    rw [← h5] at he
    exact he.2

theorem big (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h23 : ¬ (p = 2 ∧ q = 3))
    (hQ : Nat.card (Qt G) = q * p ^ 3) (hG : CD G) : False := by
  have hne : p ≠ q := hpq.ne
  have hp3 : 0 < p ^ 3 := pow_pos hp.pos 3
  have hord : ∀ x : Qt G, orderOf x ≠ p * q := by
    intro x hx
    have h1 := hG.orderOf x
    rw [hx, hQ] at h1
    have h2 : q * (q * p ^ 2) ≤ p * (q * p ^ 2) := by nlinarith
    have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hq.pos (pow_pos hp.pos 2))
    omega
  haveI := Fact.mk hq
  haveI := Fact.mk hp
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := Qt G) q
    (by rw [hQ]; exact dvd_mul_right _ _)
  have hqp : q ≤ p ^ 3 := by
    have h5 := hG.orderOf r
    rw [hr, hQ, sq] at h5
    exact Nat.le_of_mul_le_mul_left h5 hq.pos
  have hq1 : ¬ q ∣ p - 1 := fun h => by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h
    omega
  have hq2 : ¬ q ∣ p ^ 2 - 1 := fun h => by
    have h1 := Nat.sq_sub_sq p 1
    rw [one_pow] at h1
    rw [h1] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · have h2 := Nat.le_of_dvd (Nat.succ_pos p) h
      have h3 : q = p + 1 := by omega
      rcases hp.eq_two_or_odd with h4 | h4
      · exact h23 ⟨h4, by omega⟩
      · rcases hq.eq_two_or_odd with h5 | h5
        · have := hp.two_le
          omega
        · omega
    · exact hq1 h
  obtain ⟨i, hi, h1, h2⟩ := card_sylow hp hq hne hQ
  have h3 : q ∣ p ^ i - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 h2.symm
  have hi3 : i = 3 := by
    interval_cases i
    · have h4 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
        (dvd_of_normal hp hq hne hQ hord (by simpa using h1))
      have := hq.pos
      omega
    · exact absurd (by simpa using h3) hq1
    · exact absurd h3 hq2
    · rfl
  subst hi3
  have hqlt : q < p ^ 3 := by
    have h4 := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow (by norm_num) hp.one_lt)) h3
    omega
  obtain ⟨N, hNn, hN⟩ := exists_normal hp hq hne hQ h1
  have hinv : ∀ S : Subgroup (Qt G), S ≤ N → (∀ s ∈ S, r * s * r⁻¹ ∈ S) → S ≠ ⊥ → S = N :=
    fun S h4 h5 h6 => inv_eq hp hq hne hord hr hN h4 h5 hq1 hq2 h6
  -- `N` is abelian
  have hNp : IsPGroup p N := IsPGroup.of_card hN
  have hab : ∀ s ∈ N, ∀ t ∈ N, ⁅s, t⁆ = 1 := by
    haveI : Nontrivial N := by
      rw [← Finite.one_lt_card_iff_nontrivial, hN]
      exact Nat.one_lt_pow (by norm_num) hp.one_lt
    haveI := hNp.center_nontrivial
    obtain ⟨c, hc⟩ := exists_ne (1 : center N)
    have h4 : N ⊓ centralizer (N : Set (Qt G)) = N := by
      refine hinv _ inf_le_left (fun s hs => ?_) fun h5 => ?_
      · exact (inferInstance : (N ⊓ centralizer (N : Set (Qt G))).Normal).conj_mem s hs r
      · have h6 : ((c : N) : Qt G) ∈ N ⊓ centralizer (N : Set (Qt G)) :=
          ⟨(c : N).2, fun y hy => congrArg Subtype.val (mem_center_iff.1 c.2 ⟨y, hy⟩)⟩
        rw [h5, mem_bot] at h6
        exact hc (Subtype.ext (Subtype.ext h6))
    intro s hs t ht
    rw [← h4] at ht
    exact commutatorElement_eq_one_iff_mul_comm.2 (ht.2 s hs)
  -- the radical is trivial
  have hrad : ∀ u ∈ N, u ≠ 1 → ¬ ∀ v ∈ N, v ∈ K u := by
    intro u hu hu1 hv
    let R : Subgroup (Qt G) := N ⊓ ⨅ v ∈ N, K v
    have hR : ∀ {x}, x ∈ R ↔ x ∈ N ∧ ∀ v ∈ N, x ∈ K v := by
      intro x
      simp only [R, mem_inf, mem_iInf]
    have h4 : R = N := by
      refine hinv _ inf_le_left (fun s hs => ?_) fun h5 => ?_
      · rw [hR] at hs ⊢
        refine ⟨hNn.conj_mem s hs.1 r, fun v hv => ?_⟩
        have h5 := conj_mem_K r (hs.2 (r⁻¹ * v * r) (by simpa using hNn.conj_mem v hv r⁻¹))
        have h6 : r * (r⁻¹ * v * r) * r⁻¹ = v := by group
        rwa [h6] at h5
      · have h6 : u ∈ R := hR.2 ⟨hu, fun v hv' => mem_K_symm.1 (hv v hv')⟩
        rw [h5, mem_bot] at h6
        exact hu1 h6
    have h5 := hG N fun a ha b hb => by
      rw [← h4] at hb
      exact (hR.1 hb).2 a ha
    rw [hN, hQ, sq] at h5
    exact absurd (Nat.le_of_mul_le_mul_right h5 hp3) (by omega)
  -- the order of `N ⊓ K u`
  have hcard : ∀ u ∈ N, u ≠ 1 → Nat.card (N ⊓ K u : Subgroup (Qt G)) = p ∨
      Nat.card (N ⊓ K u : Subgroup (Qt G)) = p ^ 2 := by
    intro u hu hu1
    obtain ⟨j, hj, hc⟩ := (Nat.dvd_prime_pow hp).1
      (hN ▸ card_dvd_of_le (inf_le_left : N ⊓ K u ≤ N))
    interval_cases j
    · have h4 : N ⊓ K u = ⊥ := Subgroup.card_eq_one.1 (by simpa using hc)
      have h5 : u ∈ N ⊓ K u := ⟨hu, self_mem_K u⟩
      rw [h4, mem_bot] at h5
      exact absurd h5 hu1
    · left; simpa using hc
    · right; exact hc
    · have h4 : N ⊓ K u = N := eq_of_le_of_card_ge inf_le_left (by rw [hN, hc])
      exact absurd (fun v hv => (inf_eq_left.1 h4) hv) (hrad u hu hu1)
  -- there is no invariant subgroup of order `p ^ 2`
  have hno : ∀ E : Subgroup (Qt G), E ≤ N → Nat.card E = p ^ 2 → cj r E ≠ E := by
    intro E hE hc h4
    have h5 := hinv E hE (fun s hs => h4 ▸ mem_cj hs) fun h6 => by
      rw [h6, card_bot] at hc
      exact absurd hc (Nat.one_lt_pow (by norm_num) hp.one_lt).ne
    rw [h5, hN] at hc
    exact absurd (Nat.pow_right_injective hp.two_le hc) (by norm_num)
  by_cases hall : ∀ u ∈ N, u ≠ 1 → Nat.card (N ⊓ K u : Subgroup (Qt G)) = p
  · obtain ⟨U, hU⟩ := Sylow.exists_subgroup_card_pow_prime (G := N) p (n := 2)
      (by rw [hN]; exact pow_dvd_pow p (by norm_num))
    have hU' : Nat.card (U.map N.subtype) = p ^ 2 := by
      rw [card_map_of_injective N.subtype_injective, hU]
    have hUN : U.map N.subtype ≤ N := map_subtype_le U
    exact hno _ hUN hU' (plane_invariant hp hN hab hall hU' hUN r)
  · push Not at hall
    obtain ⟨u, hu, hu1, hc⟩ := hall
    have hE := (hcard u hu hu1).resolve_left hc
    have hEE := pair_trivial hp hE ⟨hu, self_mem_K u⟩ hu1 fun e he => he.2
    have hEN : N ⊓ K u ≤ N := inf_le_left
    have hE2 : Nat.card (cj r (N ⊓ K u)) = p ^ 2 := by rw [card_cj, hE]
    obtain ⟨w, hw, hw2, hw1⟩ := exists_mem_inf hp hN hE hE2 hEN (cj_le hEN)
    have h4 : N ⊓ K u = N ⊓ K w := by
      refine eq_of_le_of_card_ge (fun e he => ⟨he.1, hEE w hw e he⟩) ?_
      rw [hE]
      rcases hcard w hw.1 hw1 with h5 | h5
      · rw [h5]; exact Nat.le_self_pow (by norm_num) p
      · exact h5.le
    refine hno _ hEN hE (eq_of_le_of_card_ge ?_ (by rw [hE, hE2]))
    obtain ⟨e, he, rfl⟩ := hw2
    refine le_trans ?_ h4.ge
    rintro _ ⟨e', he', rfl⟩
    exact ⟨hNn.conj_mem e' he'.1 r, conj_mem_K r (hEE e he e' he')⟩

end CdRatio
