import Proofs.ZdgM4Chain
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Clique numbers of zero-divisor graphs of products of matrix rings

Let `R i` be finite commutative chain rings (every finite commutative principal ideal ring is a
finite product of such rings) and `2 ≤ n i ≤ 4`. We compute the clique number of the undirected
zero-divisor graph of `∀ i, Matrix (Fin (n i)) (Fin (n i)) (R i)`, assuming that at most one
factor has `n i ≥ 3` and odd nilpotency index. As a consequence we obtain the clique number of the
zero-divisor graph of `M₂(ℤ/mℤ)` for every `m ≥ 2`.

The upper bound comes from a weighted clique bound which is multiplicative under products.
-/

namespace ZdgPIR

open Matrix Finset ZdgChain
open scoped Classical

universe u v

/-! ### Weighted clique bounds for reflexive relations -/

/-- In every clique of `r`, looped elements counted `W` times plus loopless elements give at most
`W * m + e`. -/
def WB {α : Type*} (r : α → α → Prop) (m e : ℕ) : Prop :=
  ∀ C : Finset α, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → r x y) → ∀ W, 1 ≤ W →
    W * (C.filter fun x => r x x).card + (C.filter fun x => ¬r x x).card ≤ W * m + e

theorem WB.equiv {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {m e : ℕ} (hr : WB r m e)
    (f : α ≃ β) (h : ∀ x y, r x y ↔ s (f x) (f y)) : WB s m e := by
  intro C hC W hW
  have key : ∀ x, r (f.symm x) (f.symm x) ↔ s x x := fun x => by rw [h]; simp
  have := hr (C.map f.symm.toEmbedding) (fun x hx y hy ne => by
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    rw [h]
    simpa using hC a ha b hb fun c => ne (c ▸ rfl)) W hW
  simpa only [filter_map, card_map, Function.comp_def, Equiv.coe_toEmbedding, key] using this

/-- Weighted bounds multiply. -/
theorem WB.prod {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {m₁ e₁ m₂ e₂ : ℕ}
    (h₁ : WB r m₁ e₁) (h₂ : WB s m₂ e₂) (hm : 1 ≤ m₁) :
    WB (fun p q : α × β => r p.1 q.1 ∧ s p.2 q.2) (m₁ * m₂) (e₁ + e₂) := by
  intro C hC W hW
  set A := C.image Prod.fst with hAdef
  set B := C.image Prod.snd with hBdef
  have hA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → r a a' := by
    intro a ha a' ha' ne
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    obtain ⟨p', hp', rfl⟩ := mem_image.1 ha'
    exact (hC p hp p' hp' fun c => ne (congrArg Prod.fst c)).1
  have hB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → s b b' := by
    intro b hb b' hb' ne
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hb'
    exact (hC p hp p' hp' fun c => ne (congrArg Prod.snd c)).2
  set LA := A.filter fun a => r a a with hLA
  set UA := A.filter fun a => ¬r a a with hUA
  set LB := B.filter fun b => s b b with hLB
  set UB := B.filter fun b => ¬s b b with hUB
  set X := C.filter fun p => r p.1 p.1 ∧ s p.2 p.2 with hX
  set Y := C.filter fun p => ¬r p.1 p.1 ∧ s p.2 p.2 with hY
  set Z := C.filter fun p => ¬s p.2 p.2 with hZ
  have cX : X.card ≤ LA.card * LB.card := by
    rw [← card_product]
    refine card_le_card fun p hp => ?_
    obtain ⟨hp, ha, hb⟩ := mem_filter.1 hp
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_image_of_mem _ hp, ha⟩,
      mem_filter.2 ⟨mem_image_of_mem _ hp, hb⟩⟩
  have cY : Y.card ≤ UA.card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp p' hp' c => ?_
    · obtain ⟨hp, ha, -⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_image_of_mem _ hp, ha⟩
    · obtain ⟨hp, ha, -⟩ := mem_filter.1 hp
      obtain ⟨hp', -, -⟩ := mem_filter.1 hp'
      by_contra ne
      have := (hC p hp p' hp' ne).1
      rw [← c] at this
      exact ha this
  have cZ : Z.card ≤ UB.card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp p' hp' c => ?_
    · obtain ⟨hp, hb⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_image_of_mem _ hp, hb⟩
    · obtain ⟨hp, hb⟩ := mem_filter.1 hp
      obtain ⟨hp', -⟩ := mem_filter.1 hp'
      by_contra ne
      have := (hC p hp p' hp' ne).2
      rw [← c] at this
      exact hb this
  have cU : (C.filter fun p => ¬(r p.1 p.1 ∧ s p.2 p.2)).card ≤ Y.card + Z.card := by
    refine le_trans (card_le_card fun p hp => ?_) (card_union_le _ _)
    simp only [hY, hZ, mem_filter, mem_union] at hp ⊢
    tauto
  suffices H : W * X.card + (C.filter fun p => ¬(r p.1 p.1 ∧ s p.2 p.2)).card
      ≤ W * (m₁ * m₂) + (e₁ + e₂) by
    convert H using 6
  refine le_trans (Nat.add_le_add_left cU (W * X.card)) ?_
  have t₂ := h₂ B hB (W * m₁) (Nat.mul_pos hW hm)
  rw [← hLB, ← hUB] at t₂
  rcases LB.eq_empty_or_nonempty with c | ne
  · have y0 : Y.card = 0 := by
      rw [card_eq_zero, hY, filter_eq_empty_iff]
      intro p hp h
      have : p.2 ∈ LB := mem_filter.2 ⟨mem_image_of_mem _ hp, h.2⟩
      rw [c] at this
      exact notMem_empty _ this
    have x0 : X.card = 0 := by
      rw [c, card_empty, mul_zero] at cX
      omega
    rw [c, card_empty, mul_zero, zero_add] at t₂
    rw [x0, y0, mul_zero, zero_add, zero_add, ← mul_assoc]
    omega
  · have t₁ := h₁ A hA (W * LB.card) (Nat.mul_pos hW (card_pos.2 ne))
    rw [← hLA, ← hUA] at t₁
    have x1 : W * X.card ≤ W * LB.card * LA.card := by
      rw [mul_assoc, mul_comm LB.card]
      exact Nat.mul_le_mul_left _ cX
    have e3 : W * LB.card * m₁ = W * m₁ * LB.card := by ring
    rw [← mul_assoc]
    linarith

/-- Weighted bounds multiply over finitely many factors. -/
theorem WB.pi : ∀ (k : ℕ) (α : Fin k → Type u) (r : ∀ i, α i → α i → Prop) (m e : Fin k → ℕ),
    (∀ i, WB (r i) (m i) (e i)) → (∀ i, 1 ≤ m i) →
    WB (fun x y : ∀ i, α i => ∀ i, r i (x i) (y i)) (∏ i, m i) (∑ i, e i) := by
  intro k
  induction k with
  | zero =>
    intro α r m e _ _ C _ W hW
    have c : C.card ≤ 1 := card_le_one.2 fun a _ b _ => funext fun i => i.elim0
    have l : ∀ x : ∀ i, α i, ∀ i, r i (x i) (x i) := fun _ i => i.elim0
    suffices H : W * (C.filter fun x => ∀ i : Fin 0, r i (x i) (x i)).card
        + (C.filter fun x => ¬∀ i : Fin 0, r i (x i) (x i)).card
        ≤ W * ∏ i, m i + ∑ i, e i by
      convert H using 6
    rw [filter_true_of_mem fun x _ => l x, filter_false_of_mem fun x _ c => c (l x)]
    simpa using Nat.mul_le_mul_left W c
  | succ k IH =>
    intro α r m e h hm
    have := (h 0).prod (IH (fun i => α i.succ) (fun i => r i.succ) (fun i => m i.succ)
      (fun i => e i.succ) (fun i => h i.succ) fun i => hm i.succ) (hm 0)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    exact this.equiv (Fin.consEquiv α) fun x y => by simp [Fin.forall_fin_succ, Fin.consEquiv]

/-! ### The factors -/

/-- Adjacency in the undirected zero-divisor graph, loops included. -/
def Adj0 {A : Type*} [Mul A] [Zero A] (x y : A) : Prop := x * y = 0 ∨ y * x = 0

/-- The number of square-zero elements of a largest clique over the residue field. -/
def cn (n q : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then q else if n = 3 then 2 * q ^ 2 - q
  else q ^ 4 + 2 * q ^ 3 - 2 * q ^ 2

/-- The square-zero part of the clique number of one factor. -/
def mm (n q t : ℕ) : ℕ :=
  if Even t then q ^ (n ^ 2 * (t / 2)) else cn n q * q ^ (n ^ 2 * (t / 2))

/-- The number of extra elements of one factor. -/
def ee (n t : ℕ) : ℕ := if Even t then 0 else n

/-- A weighted bound together with a clique attaining it. The clique splits into a set `K` of
square-zero elements and a set `E` of the others; `ts` records that `K` annihilates itself on both
sides, and `zd` that the elements of `E` are zero divisors. -/
def Good (A : Type*) [Ring A] (m e : ℕ) (ts zd : Prop) : Prop :=
  WB (Adj0 (A := A)) m e ∧ ∃ K E : Finset A, (0 : A) ∈ K ∧ K.card = m ∧ E.card = e ∧
    (∀ x ∈ K, x * x = 0) ∧ (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Adj0 x y) ∧
    (ts → ∀ x ∈ K, ∀ y ∈ K, x * y = 0) ∧ (∀ x ∈ E, x * x ≠ 0) ∧
    (∀ x ∈ E, ∀ y ∈ E, x ≠ y → Adj0 x y) ∧ (∀ x ∈ E, ∀ y ∈ K, Adj0 x y) ∧
    (zd → ∀ x ∈ E, ∃ y ≠ 0, Adj0 x y)

theorem Good.map {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) {m e : ℕ} {ts zd : Prop}
    (h : Good A m e ts zd) : Good B m e ts zd := by
  obtain ⟨wb, K, E, k0, kc, ec, ksq, kk, kts, esq, eadj, ek, ezd⟩ := h
  have adj : ∀ x y : A, Adj0 x y ↔ Adj0 (f x) (f y) := fun x y => by
    simp only [Adj0, ← map_mul, map_eq_zero_iff f f.injective]
  have z : ∀ x y : A, f x * f y = 0 ↔ x * y = 0 := fun x y => by
    rw [← map_mul, map_eq_zero_iff f f.injective]
  have mm : ∀ (S : Finset A) (y : B), y ∈ S.map f.toEquiv.toEmbedding → ∃ x ∈ S, f x = y :=
    fun S y hy => mem_map.1 hy
  refine ⟨wb.equiv f.toEquiv adj, K.map f.toEquiv.toEmbedding, E.map f.toEquiv.toEmbedding,
    mem_map.2 ⟨0, k0, map_zero f⟩, by rw [card_map, kc], by rw [card_map, ec], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mm _ _ hx
    exact (z _ _).2 (ksq a ha)
  · intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := mm _ _ hx
    obtain ⟨b, hb, rfl⟩ := mm _ _ hy
    exact (adj _ _).1 (kk a ha b hb fun c => ne (c ▸ rfl))
  · intro t x hx y hy
    obtain ⟨a, ha, rfl⟩ := mm _ _ hx
    obtain ⟨b, hb, rfl⟩ := mm _ _ hy
    exact (z _ _).2 (kts t a ha b hb)
  · intro x hx c
    obtain ⟨a, ha, rfl⟩ := mm _ _ hx
    exact esq a ha ((z _ _).1 c)
  · intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := mm _ _ hx
    obtain ⟨b, hb, rfl⟩ := mm _ _ hy
    exact (adj _ _).1 (eadj a ha b hb fun c => ne (c ▸ rfl))
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mm _ _ hx
    obtain ⟨b, hb, rfl⟩ := mm _ _ hy
    exact (adj _ _).1 (ek a ha b hb)
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := mm _ _ hx
    obtain ⟨y, y0, hy⟩ := ezd h a ha
    exact ⟨f y, (map_ne_zero_iff f f.injective).2 y0, (adj _ _).1 hy⟩

/-- Assemble `Good` from a clique `D` of the expected size, and a weighted bound. -/
theorem Good.of_clique {A : Type*} [Ring A] {m e : ℕ} {ts zd : Prop} (wb : WB (Adj0 (A := A)) m e)
    (D : Finset A) (h0 : (0 : A) ∈ D) (hD : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Adj0 x y)
    (hc : D.card = m + e) (hk : (D.filter fun x => x * x = 0).card = m)
    (hts : ts → ∀ x ∈ D, ∀ y ∈ D, x * x = 0 → y * y = 0 → x * y = 0) (he : e = 0 ∨ 2 ≤ e) :
    Good A m e ts zd := by
  have ec : (D.filter fun x => ¬x * x = 0).card = e := by
    have := card_filter_add_card_filter_not (s := D) (fun x => x * x = 0)
    omega
  refine ⟨wb, D.filter fun x => x * x = 0, D.filter fun x => ¬x * x = 0,
    mem_filter.2 ⟨h0, mul_zero _⟩, hk, ec, fun x hx => (mem_filter.1 hx).2,
    fun x hx y hy ne => hD x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 ne,
    fun t x hx y hy => hts t x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 (mem_filter.1 hx).2
      (mem_filter.1 hy).2, fun x hx => (mem_filter.1 hx).2,
    fun x hx y hy ne => hD x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 ne,
    fun x hx y hy => hD x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
      fun c => (mem_filter.1 hx).2 (c ▸ (mem_filter.1 hy).2), fun _ x hx => ?_⟩
  have two : 1 < (D.filter fun x => ¬x * x = 0).card := by
    have := card_pos.2 ⟨x, hx⟩
    omega
  obtain ⟨y, hy, ne⟩ := exists_mem_ne two x
  refine ⟨y, fun c => (mem_filter.1 hy).2 (by rw [c, mul_zero]), ?_⟩
  exact hD x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 ne.symm

/-- A weighted bound for a clique with `0` added gives a `WB` statement. -/
theorem wb_of_insert {A : Type*} [Ring A] {m e : ℕ}
    (h : ∀ D : Finset A, (0 : A) ∈ D → (∀ x ∈ D, ∀ y ∈ D, x ≠ y → x * y = 0 ∨ y * x = 0) →
      ∀ W, 1 ≤ W → W * (D.filter fun x => x * x = 0).card
        + (D.filter fun x => ¬x * x = 0).card ≤ W * m + e) : WB (Adj0 (A := A)) m e := by
  intro C hC W hW
  have l : ∀ x : A, Adj0 x x ↔ x * x = 0 := fun x => or_self_iff
  simp only [l]
  have := h (insert 0 C) (mem_insert_self _ _) (fun x hx y hy ne => by
    rcases mem_insert.1 hx with rfl | hx
    · exact .inl (zero_mul _)
    rcases mem_insert.1 hy with rfl | hy
    · exact .inl (mul_zero _)
    exact hC x hx y hy ne) W hW
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card ?_)) (card_le_card ?_)) this
  · exact filter_subset_filter _ (subset_insert _ _)
  · exact filter_subset_filter _ (subset_insert _ _)

/-- Every factor `Mₙ(R)` with `2 ≤ n ≤ 4` over a finite chain ring is `Good`. -/
theorem good_matrix {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q n : ℕ}
    (h : Chain π t q) (hn : 2 ≤ n) (hn4 : n ≤ 4) :
    Good (Matrix (Fin n) (Fin n) R) (mm n q t) (ee n t) (Even t ∨ n ≤ 2) True := by
  have e0 : ee n t = 0 ∨ 2 ≤ ee n t := by
    unfold ee
    split_ifs
    · exact .inl rfl
    · exact .inr hn
  interval_cases n
  · have e1 : mm 2 q t = if Even t then q ^ (2 * t) else q ^ (2 * t - 1) := by
      unfold mm cn
      rw [if_neg (by decide : (2 : ℕ) ≠ 1), if_pos rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
      split_ifs with he
      · obtain ⟨k, hk⟩ := he
        congr 1
        omega
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
        rw [← pow_succ']
        congr 1
        omega
    have wb : WB (Adj0 (A := Matrix (Fin 2) (Fin 2) R)) (mm 2 q t) (ee 2 t) := by
      refine wb_of_insert fun D h0 hD W hW => ?_
      have := ZdgChain.wt_le_bnd t R π q h D ⟨h0, hD⟩ W hW
      unfold ZdgChain.wt ZdgChain.bnd at this
      rw [e1]
      unfold ee
      split_ifs at this ⊢ <;> convert this using 6
    obtain ⟨D, hD, hc, hk, hts⟩ := ZdgChain.Chain.exists_clique h
    refine Good.of_clique wb D hD.1 hD.2 ?_ ?_ (fun _ => hts) e0
    · rw [hc, e1]
      unfold ee
      split_ifs <;> omega
    · rw [e1]
      convert hk
  · have e1 : mm 3 q t = if Even t then q ^ (9 * (t / 2))
        else (2 * q ^ 2 - q) * q ^ (9 * (t / 2)) := by
      unfold mm cn
      rw [if_neg (by decide : (3 : ℕ) ≠ 1), if_neg (by decide : (3 : ℕ) ≠ 2), if_pos rfl,
        show (3 : ℕ) ^ 2 = 9 from rfl]
    have wb : WB (Adj0 (A := Matrix (Fin 3) (Fin 3) R)) (mm 3 q t) (ee 3 t) := by
      refine wb_of_insert fun D h0 hD W hW => ?_
      have := ZdgM3Chain.wt_le_bnd t R π q h D ⟨h0, hD⟩ W hW
      unfold ZdgM3Chain.wt ZdgM3Chain.bnd at this
      rw [e1]
      unfold ee
      split_ifs at this ⊢ <;> convert this using 6
    obtain ⟨D, hD, hc, hk, hts⟩ := ZdgM3Chain.Chain.exists_clique h
    refine Good.of_clique wb D hD.1 hD.2 ?_ ?_
      (fun ts x hx y hy _ _ => hts (ts.resolve_right (by omega)) x hx y hy) e0
    · rw [hc, e1]
      unfold ee
      split_ifs <;> omega
    · rw [e1]
      convert hk
  · have e1 : mm 4 q t = if Even t then q ^ (16 * (t / 2))
        else ZdgM4Chain.S q * q ^ (16 * (t / 2)) := by
      unfold mm cn ZdgM4Chain.S
      rw [if_neg (by decide : (4 : ℕ) ≠ 1), if_neg (by decide : (4 : ℕ) ≠ 2),
        if_neg (by decide : (4 : ℕ) ≠ 3), show (4 : ℕ) ^ 2 = 16 from rfl]
    have wb : WB (Adj0 (A := Matrix (Fin 4) (Fin 4) R)) (mm 4 q t) (ee 4 t) := by
      refine wb_of_insert fun D h0 hD W hW => ?_
      have := ZdgM4Chain.wt_le_bnd t R π q h D ⟨h0, hD⟩ W hW
      unfold ZdgM4Chain.wt ZdgM4Chain.bnd at this
      rw [e1]
      unfold ee
      split_ifs at this ⊢ <;> convert this using 6
    obtain ⟨D, hD, hc, hk, hts⟩ := ZdgM4Chain.Chain.exists_clique h
    refine Good.of_clique wb D hD.1 hD.2 ?_ ?_
      (fun ts x hx y hy _ _ => hts (ts.resolve_right (by omega)) x hx y hy) e0
    · rw [hc, e1]
      unfold ee
      split_ifs <;> omega
    · rw [e1]
      convert hk

/-! ### Products -/

theorem WB.pi' {ι : Type v} [Fintype ι] (α : ι → Type u) (r : ∀ i, α i → α i → Prop)
    (m e : ι → ℕ) (h : ∀ i, WB (r i) (m i) (e i)) (hm : ∀ i, 1 ≤ m i) :
    WB (fun x y : ∀ i, α i => ∀ i, r i (x i) (y i)) (∏ i, m i) (∑ i, e i) := by
  set f := (Fintype.equivFin ι).symm with hf
  have := WB.pi (Fintype.card ι) (fun j => α (f j)) (fun j => r (f j)) (fun j => m (f j))
    (fun j => e (f j)) (fun j => h _) (fun j => hm _)
  rw [Equiv.prod_comp f m, Equiv.sum_comp f e] at this
  refine this.equiv (Equiv.piCongrLeft α f) fun x y => ?_
  have key : ∀ (z : ∀ j, α (f j)) j, Equiv.piCongrLeft α f z (f j) = z j := fun z j =>
    Equiv.piCongrLeft_apply_apply α f z j
  constructor
  · intro H i
    obtain ⟨j, rfl⟩ := f.surjective i
    rw [key, key]
    exact H j
  · intro H j
    rw [← key x j, ← key y j]
    exact H _

/-- A nonzero zero divisor. -/
def IsVertex {A : Type*} [Ring A] (x : A) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0 ∨ y * x = 0

/-- The undirected zero-divisor graph of a ring. -/
def zdg (A : Type*) [Ring A] : SimpleGraph {x : A // IsVertex x} where
  Adj x y := x ≠ y ∧ (x.1 * y.1 = 0 ∨ y.1 * x.1 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The clique number of the zero-divisor graph of a product of `Good` rings. -/
theorem cliqueNum_pi {ι : Type v} [Fintype ι] (A : ι → Type u) [∀ i, Ring (A i)]
    [∀ i, Finite (A i)] (m e : ι → ℕ) (ts : ι → Prop) (h : ∀ i, Good (A i) (m i) (e i) (ts i) True)
    (hm : ∀ i, 1 ≤ m i) (one : ∀ i j, ¬ts i → ¬ts j → i = j) :
    (zdg (∀ i, A i)).cliqueNum = ∏ i, m i + ∑ i, e i - 1 := by
  classical
  have : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite _
  choose wb K E k0 kc ec ksq kk kts esq eadj ek ezd using h
  have : Fintype {x : ∀ i, A i // IsVertex x} := Fintype.ofFinite _
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (zdg (∀ i, A i)).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    set C := insert 0 (s.map (Function.Embedding.subtype _)) with hC
    have z : (0 : ∀ i, A i) ∉ s.map (Function.Embedding.subtype _) := fun c => by
      obtain ⟨x, -, e⟩ := mem_map.1 c
      exact x.2.1 e
    have Cc : C.card = s.card + 1 := by rw [hC, card_insert_of_notMem z, card_map]
    have Cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ i, Adj0 (x i) (y i) := by
      intro x hx y hy ne i
      rcases mem_insert.1 hx with rfl | hx
      · exact .inl (zero_mul _)
      rcases mem_insert.1 hy with rfl | hy
      · exact .inl (mul_zero _)
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
      rcases (hs.isClique ha hb fun c => ne (c ▸ rfl)).2 with c | c
      · exact .inl (congrFun c i)
      · exact .inr (congrFun c i)
    have := WB.pi' A (fun i => Adj0 (A := A i)) m e wb hm C Cl 1 le_rfl
    rw [one_mul, one_mul, card_filter_add_card_filter_not] at this
    omega
  · set Q := Fintype.piFinset K with hQ
    set J := (univ.sigma E).image fun p : Σ i, A i => Pi.single p.1 p.2 with hJ
    have E0 : ∀ i, ∀ a ∈ E i, a ≠ 0 := fun i a ha c => esq i a ha (by rw [c, mul_zero])
    have Qsq : ∀ x ∈ Q, x * x = 0 := fun x hx =>
      funext fun i => ksq i _ (Fintype.mem_piFinset.1 hx i)
    have Jm : ∀ x ∈ J, ∃ i, ∃ a ∈ E i, x = Pi.single i a := fun x hx => by
      obtain ⟨⟨i, a⟩, hp, rfl⟩ := mem_image.1 hx
      exact ⟨i, a, (mem_sigma.1 hp).2, rfl⟩
    have sl : ∀ (i : ι) (a : A i) (y : ∀ i, A i), a * y i = 0 → Pi.single i a * y = 0 := by
      intro i a y c
      funext l
      by_cases hl : l = i
      · subst hl; simpa using c
      · simp [hl]
    have sr : ∀ (i : ι) (a : A i) (y : ∀ i, A i), y i * a = 0 → y * Pi.single i a = 0 := by
      intro i a y c
      funext l
      by_cases hl : l = i
      · subst hl; simpa using c
      · simp [hl]
    have Jsq : ∀ x ∈ J, x * x ≠ 0 := fun x hx c => by
      obtain ⟨i, a, ha, rfl⟩ := Jm x hx
      have := congrFun c i
      simp only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] at this
      exact esq i a ha this
    have dis : Disjoint Q J := disjoint_left.2 fun x hx hx' => Jsq x hx' (Qsq x hx)
    have Jc : J.card = ∑ i, e i := by
      rw [hJ, card_image_of_injOn, card_sigma]
      · exact sum_congr rfl fun i _ => ec i
      rintro ⟨i, a⟩ hp ⟨j, b⟩ hp' c
      have ha := (mem_sigma.1 hp).2
      have c' := congrFun c i
      simp only [Pi.single_eq_same] at c'
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same] at c'
        rw [c']
      · rw [Pi.single_eq_of_ne hij] at c'
        exact absurd c' (E0 i a ha)
    have QQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → x * y = 0 ∨ y * x = 0 := by
      intro x hx y hy _
      have hx := Fintype.mem_piFinset.1 hx
      have hy := Fintype.mem_piFinset.1 hy
      by_cases all : ∀ i, ts i
      · exact .inl (funext fun i => kts i (all i) _ (hx i) _ (hy i))
      obtain ⟨j, hj⟩ := not_forall.1 all
      have oth : ∀ i, i ≠ j → ts i := fun i ne => by
        by_contra c
        exact ne (one i j c hj)
      have aj : Adj0 (x j) (y j) := by
        by_cases c : x j = y j
        · rw [c]
          exact .inl (ksq j _ (hy j))
        · exact kk j _ (hx j) _ (hy j) c
      rcases aj with a | a
      · refine .inl (funext fun i => ?_)
        by_cases c : i = j
        · subst c; exact a
        · exact kts i (oth i c) _ (hx i) _ (hy i)
      · refine .inr (funext fun i => ?_)
        by_cases c : i = j
        · subst c; exact a
        · exact kts i (oth i c) _ (hy i) _ (hx i)
    have JQ : ∀ x ∈ J, ∀ y ∈ Q, x * y = 0 ∨ y * x = 0 := by
      intro x hx y hy
      obtain ⟨i, a, ha, rfl⟩ := Jm x hx
      rcases ek i a ha _ (Fintype.mem_piFinset.1 hy i) with c | c
      · exact .inl (sl i a y c)
      · exact .inr (sr i a y c)
    have JJ : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → x * y = 0 ∨ y * x = 0 := by
      intro x hx y hy ne
      obtain ⟨i, a, ha, rfl⟩ := Jm x hx
      obtain ⟨j, b, hb, rfl⟩ := Jm y hy
      by_cases hij : i = j
      · subst hij
        rcases eadj i a ha b hb fun c => ne (c ▸ rfl) with c | c
        · exact .inl (sl i a _ (by simpa using c))
        · exact .inr (sl i b _ (by simpa using c))
      · exact .inl (sl i a _ (by rw [Pi.single_eq_of_ne hij, mul_zero]))
    have vert : ∀ x ∈ Q ∪ J, x ≠ 0 → IsVertex x := by
      intro x hx x0
      refine ⟨x0, ?_⟩
      rcases mem_union.1 hx with hx | hx
      · exact ⟨x, x0, .inl (Qsq x hx)⟩
      obtain ⟨i, a, ha, rfl⟩ := Jm x hx
      obtain ⟨y, y0, hy⟩ := ezd i trivial a ha
      refine ⟨Pi.single i y, fun c => y0 (by simpa using congrFun c i), ?_⟩
      rcases hy with c | c
      · exact .inl (sl i a _ (by simpa using c))
      · exact .inr (sl i y _ (by simpa using c))
    set s := (Q ∪ J).subtype IsVertex with hs
    have Q0 : (0 : ∀ i, A i) ∈ Q := Fintype.mem_piFinset.2 k0
    have cl : (zdg (∀ i, A i)).IsClique (s : Set {x : ∀ i, A i // IsVertex x}) := by
      intro x hx y hy ne
      refine ⟨ne, ?_⟩
      have hx := mem_subtype.1 hx
      have hy := mem_subtype.1 hy
      have ne' : x.1 ≠ y.1 := fun c => ne (Subtype.ext c)
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact QQ _ hx _ hy ne'
      · exact (JQ _ hy _ hx).symm
      · exact JQ _ hx _ hy
      · exact JJ _ hx _ hy ne'
    refine le_trans (le_of_eq ?_) cl.card_le_cliqueNum
    have sc : s.card = ((Q ∪ J).erase 0).card := by
      rw [hs, card_subtype]
      congr 1
      ext x
      rw [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, vert x h.2 h.1⟩⟩
    rw [sc, card_erase_of_mem (mem_union_left _ Q0), card_union_of_disjoint dis, Jc, hQ,
      Fintype.card_piFinset]
    simp only [kc]

/-! ### Principal ideal rings -/

/-- Ring isomorphisms preserve the zero-divisor graph. -/
def zdgIso {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) : zdg A ≃g zdg B where
  toEquiv := f.toEquiv.subtypeEquiv fun x => by
    have z : ∀ a : A, f a = 0 ↔ a = 0 := fun a => map_eq_zero_iff f f.injective
    have m : ∀ a b : A, f a * f b = 0 ↔ a * b = 0 := fun a b => by rw [← map_mul, z]
    change IsVertex x ↔ IsVertex (f x)
    unfold IsVertex
    refine and_congr (not_congr (z x).symm) ⟨?_, ?_⟩
    · rintro ⟨y, y0, h⟩
      exact ⟨f y, mt (z y).1 y0, by rwa [m, m]⟩
    · rintro ⟨y, y0, h⟩
      obtain ⟨y, rfl⟩ := f.surjective y
      exact ⟨y, mt (z y).2 y0, by rwa [m, m] at h⟩
  map_rel_iff' := by
    intro a b
    have m : ∀ a b : A, f a * f b = 0 ↔ a * b = 0 := fun a b => by
      rw [← map_mul, map_eq_zero_iff f f.injective]
    refine and_congr (not_congr (Equiv.apply_eq_iff_eq _)) ?_
    exact or_congr (m _ _) (m _ _)

/-- Matrices over a product of rings are tuples of matrices. -/
def matPi (n : ℕ) {ι : Type*} (S : ι → Type*) [∀ i, CommRing (S i)] :
    Matrix (Fin n) (Fin n) (∀ i, S i) ≃+* ∀ i, Matrix (Fin n) (Fin n) (S i) where
  toFun x i := Matrix.of fun a b => x a b i
  invFun y := Matrix.of fun a b i => y i a b
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    funext i
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply]

/-- The clique number of `Γ(Mₙ(R))` for `R` a finite product of finite chain rings `S i`,
`2 ≤ n ≤ 4`, provided `n = 2` or at most one factor has odd nilpotency index. -/
theorem cliqueNum_matrix_pir {R : Type*} [CommRing R] {ι : Type v} [Fintype ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (f : R ≃+* ∀ i, S i)
    (π : ∀ i, S i) (t q : ι → ℕ) (h : ∀ i, Chain (π i) (t i) (q i)) {n : ℕ} (hn : 2 ≤ n)
    (hn4 : n ≤ 4) (one : n = 2 ∨ ∀ i j, ¬Even (t i) → ¬Even (t j) → i = j) :
    (zdg (Matrix (Fin n) (Fin n) R)).cliqueNum
      = ∏ i, mm n (q i) (t i) + ∑ i, ee n (t i) - 1 := by
  have : Finite R := Finite.of_equiv _ f.toEquiv.symm
  have : ∀ i, Finite (Matrix (Fin n) (Fin n) (S i)) := fun i =>
    inferInstanceAs (Finite (Fin n → Fin n → S i))
  have : Finite (Matrix (Fin n) (Fin n) R) := inferInstanceAs (Finite (Fin n → Fin n → R))
  have : Finite {x : Matrix (Fin n) (Fin n) R // IsVertex x} := inferInstance
  have : Finite {x : ∀ i, Matrix (Fin n) (Fin n) (S i) // IsVertex x} := inferInstance
  rw [ZdgChain.cliqueNum_iso (zdgIso (f.mapMatrix.trans (matPi n S)))]
  refine cliqueNum_pi _ _ _ (fun i => Even (t i) ∨ n ≤ 2) (fun i => good_matrix (h i) hn hn4)
    (fun i => ?_) fun i j hi hj => ?_
  · have hq := (h i).two_le
    have c : 1 ≤ cn n (q i) := by
      unfold cn
      have a : q i ≤ q i ^ 2 := Nat.le_self_pow two_ne_zero _
      have b : q i ^ 2 ≤ q i ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have b' : q i ^ 3 ≤ q i ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      split_ifs <;> omega
    have p : 1 ≤ q i ^ (n ^ 2 * (t i / 2)) := Nat.one_le_pow _ _ (by omega)
    unfold mm
    split_ifs
    · exact p
    · exact Nat.mul_pos c p
  · rcases one with rfl | one
    · exact absurd (.inr le_rfl) hi
    · exact one i j (fun c => hi (.inl c)) fun c => hj (.inl c)

/-- The clique number of `Γ(Mₙ(ℤ/mℤ))`. -/
theorem cliqueNum_matrix_zmod (m : ℕ) (hm : m ≠ 0) {n : ℕ} (hn : 2 ≤ n) (hn4 : n ≤ 4)
    (one : n = 2 ∨ ∀ p ∈ m.primeFactors, ∀ p' ∈ m.primeFactors, ¬Even (m.factorization p) →
      ¬Even (m.factorization p') → p = p') :
    (zdg (Matrix (Fin n) (Fin n) (ZMod m))).cliqueNum
      = ∏ p ∈ m.primeFactors, mm n p (m.factorization p)
        + ∑ p ∈ m.primeFactors, ee n (m.factorization p) - 1 := by
  have pr : ∀ p : m.primeFactors, Fact (p : ℕ).Prime := fun p =>
    ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have pos : ∀ p : m.primeFactors, 1 ≤ m.factorization p := fun p =>
    (Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd hm
      (Nat.dvd_of_mem_primeFactors p.2)
  have : ∀ p : m.primeFactors, NeZero ((p : ℕ) ^ m.factorization p) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [cliqueNum_matrix_pir (fun p : m.primeFactors => ZMod ((p : ℕ) ^ m.factorization p))
    (ZMod.equivPi m hm) (fun p => ((p : ℕ) : ZMod ((p : ℕ) ^ m.factorization p)))
    (fun p => m.factorization p) (fun p => p) (fun p => chain_zmod _ _ (pos p)) hn hn4,
    prod_coe_sort m.primeFactors fun p => mm n p (m.factorization p),
    sum_coe_sort m.primeFactors fun p => ee n (m.factorization p)]
  exact one.imp_right fun h i j hi hj => Subtype.ext (h i i.2 j j.2 hi hj)

/-- The clique number of `Γ(M₂(ℤ/mℤ))` for every `m ≠ 0`. -/
theorem cliqueNum_two_zmod (m : ℕ) (hm : m ≠ 0) :
    (zdg (Matrix (Fin 2) (Fin 2) (ZMod m))).cliqueNum
      = ∏ p ∈ m.primeFactors, (if Even (m.factorization p) then p ^ (2 * m.factorization p)
          else p ^ (2 * m.factorization p - 1))
        + 2 * (m.primeFactors.filter fun p => ¬Even (m.factorization p)).card - 1 := by
  rw [cliqueNum_matrix_zmod m hm le_rfl (by omega) (.inl rfl)]
  congr 2
  · refine prod_congr rfl fun p _ => ?_
    unfold mm cn
    rw [if_neg (by decide : (2 : ℕ) ≠ 1), if_pos rfl, show (2 : ℕ) ^ 2 = 4 from rfl]
    split_ifs with he
    · obtain ⟨k, hk⟩ := he
      congr 1
      omega
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
      rw [← pow_succ']
      congr 1
      omega
  · unfold ee
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_comm]

/-- The same value in closed form: `m ^ 2 / s + 2 * ν(s) - 1`, where `s` is the product of the
primes dividing `m` with odd exponent and `ν(s)` is their number. -/
theorem cliqueNum_two_zmod' (m : ℕ) (hm : m ≠ 0) :
    (zdg (Matrix (Fin 2) (Fin 2) (ZMod m))).cliqueNum
      = m ^ 2 / (∏ p ∈ m.primeFactors.filter fun p => ¬Even (m.factorization p), p)
        + 2 * (m.primeFactors.filter fun p => ¬Even (m.factorization p)).card - 1 := by
  set s := ∏ p ∈ m.primeFactors.filter fun p => ¬Even (m.factorization p), p with hs
  have s0 : 0 < s := prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos
  have e : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have := Nat.prod_factorization_pow_eq_self hm
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have key : (∏ p ∈ m.primeFactors, if Even (m.factorization p) then p ^ (2 * m.factorization p)
      else p ^ (2 * m.factorization p - 1)) * s = m ^ 2 := by
    rw [show m ^ 2 = ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 by rw [prod_pow, e], hs,
      prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    by_cases he : Even (m.factorization p)
    · rw [if_pos he, if_neg (not_not.2 he), mul_one, ← pow_mul, mul_comm]
    · rw [if_neg he, if_pos he, ← pow_succ, ← pow_mul]
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
      congr 1
      omega
  rw [cliqueNum_two_zmod m hm, ← key, Nat.mul_div_cancel _ s0]

end ZdgPIR
