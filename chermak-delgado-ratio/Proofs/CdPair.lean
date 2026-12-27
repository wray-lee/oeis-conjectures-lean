import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The commutator pairing of `G / Z(G)`

`Q` is the quotient of `G` by its center. For `u v : Q` the commutator of lifts `br u v : G` does not
depend on the lifts.
-/

namespace CdRatio

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The quotient by the center. -/
abbrev Qt (G : Type*) [Group G] := G ⧸ center G

/-- The commutator of lifts. -/
noncomputable def br (u v : Qt G) : G := ⁅u.out, v.out⁆

theorem br_mk (x y : G) : br (x : Qt G) (y : Qt G) = ⁅x, y⁆ := by
  obtain ⟨⟨z, hz⟩, h1⟩ := QuotientGroup.mk_out_eq_mul (center G) x
  obtain ⟨⟨w, hw⟩, h2⟩ := QuotientGroup.mk_out_eq_mul (center G) y
  rw [br, h1, h2]
  simp only [commutatorElement_def]
  have hz' := mem_center_iff.1 hz
  have hw' := mem_center_iff.1 hw
  have e1 : x * z * (y * w) = x * y * (z * w) := by
    rw [mul_assoc, ← mul_assoc z, ← hz' y]; group
  have e2 : (x * z)⁻¹ * (y * w)⁻¹ = (z * w)⁻¹ * (x⁻¹ * y⁻¹) := by
    have : y * w * (x * z) = y * x * (z * w) := by
      rw [mul_assoc, ← mul_assoc w, ← hw' x, mul_assoc x, ← hz' w]; group
    rw [← mul_inv_rev, this]; group
  rw [e1, mul_assoc _ (x * z)⁻¹, e2]
  group

theorem br_self (u : Qt G) : br u u = 1 := by simp [br]

theorem br_symm (u v : Qt G) : br v u = (br u v)⁻¹ := by simp [br, commutatorElement_inv]

theorem br_comm {u v : Qt G} (h : br u v = 1) : br v u = 1 := by rw [br_symm, h, inv_one]

theorem mk_br (u v : Qt G) : ((br u v : G) : Qt G) = ⁅u, v⁆ := by
  induction u using QuotientGroup.induction_on
  induction v using QuotientGroup.induction_on
  rw [br_mk]; rfl

/-- If `v, v'` commute with `u` in `Q`, then `br u` is multiplicative there. -/
theorem br_mul {u v v' : Qt G} (h : ⁅u, v'⁆ = 1) : br u (v * v') = br u v * br u v' := by
  have hc : br u v' ∈ center G := by rw [← QuotientGroup.eq_one_iff, mk_br, h]
  induction u using QuotientGroup.induction_on with | H x =>
  induction v using QuotientGroup.induction_on with | H y =>
  induction v' using QuotientGroup.induction_on with | H z =>
  rw [← QuotientGroup.mk_mul, br_mk, br_mk, br_mk]
  rw [br_mk] at hc
  have h1 : ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [h1, mem_center_iff.1 hc y, mul_inv_cancel_right]

/-- The centralizer of `u` with respect to the pairing: the image of the centralizer of a lift. -/
def K (u : Qt G) : Subgroup (Qt G) where
  carrier := {v | br u v = 1}
  one_mem' := by
    change br u 1 = 1
    induction u using QuotientGroup.induction_on with | H x =>
    rw [← QuotientGroup.mk_one, br_mk, commutatorElement_one_right]
  mul_mem' {a b} ha hb := by
    change br u (a * b) = 1
    have h : ⁅u, b⁆ = 1 := by rw [← mk_br, show br u b = 1 from hb]; rfl
    rw [br_mul h, show br u a = 1 from ha, show br u b = 1 from hb, one_mul]
  inv_mem' {a} ha := by
    change br u a⁻¹ = 1
    have ha' : br u a = 1 := ha
    induction u using QuotientGroup.induction_on with | H x =>
    induction a using QuotientGroup.induction_on with | H y =>
    rw [← QuotientGroup.mk_inv, br_mk]
    rw [br_mk] at ha'
    exact commutatorElement_eq_one_iff_commute.2
      (commutatorElement_eq_one_iff_commute.1 ha').inv_right

theorem mem_K {u v : Qt G} : v ∈ K u ↔ br u v = 1 := Iff.rfl

theorem self_mem_K (u : Qt G) : u ∈ K u := br_self u

theorem mem_K_symm {u v : Qt G} : v ∈ K u ↔ u ∈ K v := ⟨br_comm, br_comm⟩

theorem comm_of_mem_K {u v : Qt G} (h : v ∈ K u) : u * v = v * u := by
  have : ⁅u, v⁆ = 1 := by rw [← mk_br, mem_K.1 h]; rfl
  exact commutatorElement_eq_one_iff_mul_comm.1 this

/-- Every subgroup whose preimage in `G` is abelian is small. -/
def CD (G : Type*) [Group G] : Prop :=
  ∀ B : Subgroup (Qt G), (∀ u ∈ B, ∀ v ∈ B, v ∈ K u) → Nat.card B ^ 2 ≤ Nat.card (Qt G)

theorem CD.orderOf (h : CD G) (u : Qt G) : orderOf u ^ 2 ≤ Nat.card (Qt G) := by
  rw [← Nat.card_zpowers]
  refine h _ fun a ha b hb => ?_
  have h1 : a ∈ K u := (zpowers_le.2 (self_mem_K u)) ha
  exact (zpowers_le.2 (mem_K_symm.1 h1)) hb

/-- Conjugation does not change the pairing if it is central. -/
theorem br_conj {u v : Qt G} (r : Qt G) (h : ⁅u, v⁆ = 1) :
    br (r * u * r⁻¹) (r * v * r⁻¹) = br u v := by
  have hc : br u v ∈ center G := by rw [← QuotientGroup.eq_one_iff, mk_br, h]
  induction u using QuotientGroup.induction_on with | H x =>
  induction v using QuotientGroup.induction_on with | H y =>
  induction r using QuotientGroup.induction_on with | H z =>
  rw [br_mk] at hc
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, br_mk, br_mk]
  have h1 : ⁅z * x * z⁻¹, z * y * z⁻¹⁆ = z * ⁅x, y⁆ * z⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [h1, mem_center_iff.1 hc z, mul_inv_cancel_right]

/-- Conjugation maps `K u` to `K (r u r⁻¹)`. -/
theorem conj_mem_K {u v : Qt G} (r : Qt G) (h : v ∈ K u) : r * v * r⁻¹ ∈ K (r * u * r⁻¹) := by
  have h1 : ⁅u, v⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 (comm_of_mem_K h)
  rw [mem_K, br_conj r h1]
  exact h

/-- An element of `Q` that pairs trivially with everything is trivial. -/
theorem eq_one_of_K {u : Qt G} (h : ∀ v, v ∈ K u) : u = 1 := by
  induction u using QuotientGroup.induction_on with | H x =>
  rw [QuotientGroup.eq_one_iff, mem_center_iff]
  intro y
  have h1 := h (y : Qt G)
  rw [mem_K, br_mk] at h1
  exact (commutatorElement_eq_one_iff_mul_comm.1 h1).symm

/-- Lemma T: `r` of order prime to `p` that commutes with a normal `p`-subgroup `N` of `Q`
pairs trivially with `N`. -/
theorem mem_K_of_comm {r u : Qt G} (h : ⁅r, u⁆ = 1) (hc : (orderOf r).Coprime (orderOf u)) :
    u ∈ K r := by
  have h' : ⁅u, r⁆ = 1 := by rw [← commutatorElement_inv, h, inv_one]
  have pow2 : ∀ {a b : Qt G}, ⁅a, b⁆ = 1 → ∀ n : ℕ, br a (b ^ n) = br a b ^ n := by
    intro a b hab n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact (K a).one_mem
    | succ n ih => rw [pow_succ, br_mul hab, ih, pow_succ]
  have h1 : br r u ^ orderOf u = 1 := by
    rw [← pow2 h, pow_orderOf_eq_one]; exact (K r).one_mem
  have h2 : br r u ^ orderOf r = 1 := by
    rw [br_symm u r, inv_pow, ← pow2 h', pow_orderOf_eq_one,
      show br u 1 = 1 from (K u).one_mem, inv_one]
  have h3 : orderOf (br r u) ∣ 1 := by
    rw [← hc]; exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h1)
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)

section Fixed

variable {Q : Type*} [Group Q] [Finite Q] {p q : ℕ}

/-- If `r` has order `q` and no element has order `p * q`, then `q ∣ |S| - 1` for every
`p`-subgroup `S` that is normalized by `r`. -/
theorem card_modEq_one (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hord : ∀ x : Q, orderOf x ≠ p * q) {r : Q} (hr : orderOf r = q) (S : Subgroup Q)
    (hS : ∀ s ∈ S, r * s * r⁻¹ ∈ S) (hSp : IsPGroup p S) : Nat.card S ≡ 1 [MOD q] := by
  classical
  haveI := Fact.mk hq
  haveI := Fact.mk hp
  haveI := Fintype.ofFinite S
  let f : Function.End S := fun s => ⟨r * s * r⁻¹, hS s s.2⟩
  have hf : ∀ (n : ℕ) (s : S), (((f ^ n) s : S) : Q) = r ^ n * s * (r ^ n)⁻¹ := by
    intro n
    induction n with
    | zero =>
      intro s
      rw [pow_zero, pow_zero, one_mul, inv_one, mul_one]
      rfl
    | succ n ih =>
      intro s
      have : (f ^ (n + 1)) s = f ((f ^ n) s) := by rw [pow_succ']; rfl
      rw [this]
      change r * (((f ^ n) s : S) : Q) * r⁻¹ = _
      rw [ih, pow_succ']; group
  have h1 : f ^ q ^ 1 = 1 := by
    funext s
    apply Subtype.ext
    rw [hf, pow_one, ← hr, pow_orderOf_eq_one, one_mul, inv_one, mul_one]
    rfl
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  rw [Nat.card_eq_fintype_card]
  refine h2.trans ?_
  have h3 : ∀ s : S, s ∈ Function.fixedPoints f ↔ s = 1 := by
    intro s
    constructor
    · intro hs
      have h4 : r * (s : Q) * r⁻¹ = s := congrArg Subtype.val hs
      have h5 : Commute (s : Q) r := (mul_inv_eq_iff_eq_mul.1 h4).symm
      by_contra hne
      obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.1 hSp) s
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact hne (orderOf_eq_one_iff.1 (by rw [hj, pow_zero]))
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have h6 : orderOf ((s : Q) ^ p ^ i) = p := by
        have h7 : orderOf (s : Q) = p ^ (i + 1) := by rw [orderOf_coe, hj]
        rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (h7 ▸ pow_dvd_pow p (Nat.le_succ i)), h7,
          pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
      apply hord ((s : Q) ^ p ^ i * r)
      rw [(h5.pow_left _).orderOf_mul_eq_mul_orderOf_of_coprime, h6, hr]
      rw [h6, hr]; exact (Nat.coprime_primes hp hq).2 hpq
    · rintro rfl
      apply Subtype.ext
      change r * 1 * r⁻¹ = 1
      group
  have h4 : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨1, (h3 1).2 rfl⟩, fun x => Subtype.ext ((h3 x).1 x.2)⟩
  rw [h4]

end Fixed

end CdRatio
