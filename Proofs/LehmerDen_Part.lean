import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators

/-!
Rearranging a sum over maps `ι → P` by grouping according to the fibre
partition into non-empty parts, and isolating the sum over embeddings.
-/

open Finset

namespace LehmerLim

private noncomputable def fibrePart {ι P : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq P]
    (f : ι → P) : Finpartition (univ : Finset ι) :=
  Finpartition.ofSetoid (Setoid.ker f)

private noncomputable def fibreEquiv (ι P : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P] :
    (ι → P) ≃ Σ π : Finpartition (univ : Finset ι), {b // b ∈ π.parts} ↪ P where
  toFun f :=
    ⟨fibrePart f,
      ⟨fun b => f ((fibrePart f).nonempty_of_mem_parts b.2).choose,
        fun b₁ b₂ h => Subtype.ext <| by
          have h₁ := ((fibrePart f).nonempty_of_mem_parts b₁.2).choose_spec
          have h₂ := ((fibrePart f).nonempty_of_mem_parts b₂.2).choose_spec
          have hx₁ := (fibrePart f).part_eq_of_mem b₁.2 h₁
          have hx₂ := (fibrePart f).part_eq_of_mem b₂.2 h₂
          have hmem : ((fibrePart f).nonempty_of_mem_parts b₂.2).choose ∈ (fibrePart f).part
              ((fibrePart f).nonempty_of_mem_parts b₁.2).choose :=
            (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)).2 h
          rw [hx₁] at hmem
          exact (fibrePart f).eq_of_mem_parts b₁.2 b₂.2 hmem h₂⟩⟩
  invFun x i := x.2 ⟨x.1.part i, x.1.part_mem.2 (mem_univ i)⟩
  left_inv f := by
    funext i
    dsimp only
    have hx := ((fibrePart f).nonempty_of_mem_parts
      ((fibrePart f).part_mem.2 (mem_univ i))).choose_spec
    exact ((Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)).1 hx).symm
  right_inv x := by
    rcases x with ⟨π, e⟩
    let f : ι → P := fun i => e ⟨π.part i, π.part_mem.2 (mem_univ i)⟩
    have hpart : ∀ i : ι, (fibrePart f).part i = π.part i := by
      intro i
      ext j
      simp only [fibrePart, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def, f,
        EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
      exact eq_comm.trans (π.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)).symm
    have hπ : fibrePart f = π := by
      ext b
      constructor
      · intro hb
        obtain ⟨i, hi⟩ := (fibrePart f).nonempty_of_mem_parts hb
        have := (fibrePart f).part_eq_of_mem hb hi
        rw [← this, hpart i]
        exact π.part_mem.2 (mem_univ i)
      · intro hb
        obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hb
        have := π.part_eq_of_mem hb hi
        rw [← this, ← hpart i]
        exact (fibrePart f).part_mem.2 (mem_univ i)
    refine Sigma.ext hπ ?_
    have hheq : ∀ (π₁ π₂ : Finpartition (univ : Finset ι)) (h : π₁ = π₂)
        (e₁ : {b // b ∈ π₁.parts} ↪ P) (e₂ : {b // b ∈ π₂.parts} ↪ P),
        (∀ b : {b // b ∈ π₁.parts}, e₁ b = e₂ ⟨b.1, h ▸ b.2⟩) → HEq e₁ e₂ := by
      rintro π₁ _ rfl e₁ e₂ he
      exact heq_of_eq (DFunLike.ext _ _ he)
    refine hheq _ _ hπ _ _ fun b => ?_
    have hx := ((fibrePart f).nonempty_of_mem_parts b.2).choose_spec
    have hp := (fibrePart f).part_eq_of_mem b.2 hx
    change e ⟨π.part _, _⟩ = e ⟨b.1, _⟩
    exact congrArg e (Subtype.ext ((hpart _).symm.trans hp))

/-- Sum over all maps, grouped by the partition into fibres. -/
theorem sum_fibres {ι P V A : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P]
    [AddCommMonoid A] (Φ : (P → Option V) → A) (g : Finset ι → V) :
    ∑ f : ι → P,
        Φ (fun p =>
          if (univ.filter fun i => f i = p).Nonempty then
            some (g (univ.filter fun i => f i = p))
          else none) =
      ∑ π : Finpartition (univ : Finset ι), ∑ e : {b // b ∈ π.parts} ↪ P,
        Φ (fun p => if h : ∃ b, e b = p then some (g (Classical.choose h).1) else none) := by
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_equiv (fibreEquiv ι P) _ _ fun f => ?_
  congr 1
  funext p
  set π := fibrePart f
  set e : {b // b ∈ π.parts} ↪ P := (fibreEquiv ι P f).2
  have he_apply : ∀ b : {b // b ∈ π.parts},
      e b = f (π.nonempty_of_mem_parts b.2).choose := fun _ => rfl
  have hfilt : ∀ b : {b // b ∈ π.parts}, e b = p → univ.filter (fun i => f i = p) = b.1 := by
    intro b hb
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have hx := (π.nonempty_of_mem_parts b.2).choose_spec
    have hfe : f (π.nonempty_of_mem_parts b.2).choose = p := (he_apply b).symm.trans hb
    constructor
    · intro hi
      have hmem : i ∈ π.part (π.nonempty_of_mem_parts b.2).choose :=
        (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)).2 (hfe.trans hi.symm)
      rwa [π.part_eq_of_mem b.2 hx] at hmem
    · intro hi
      have hmem : i ∈ π.part (π.nonempty_of_mem_parts b.2).choose :=
        (π.part_eq_of_mem b.2 hx).symm ▸ hi
      have hrel := (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)).1 hmem
      exact hrel.symm.trans hfe
  change (if (univ.filter fun i => f i = p).Nonempty then
      some (g (univ.filter fun i => f i = p)) else none) =
    if h : ∃ b : {b // b ∈ π.parts}, e b = p then some (g (Classical.choose h).1) else none
  by_cases h : ∃ b : {b // b ∈ π.parts}, e b = p
  · simp only [h, ↓reduceDIte]
    have hf := hfilt (Classical.choose h) (Classical.choose_spec h)
    simp only [hf, π.nonempty_of_mem_parts (Classical.choose h).2, ↓reduceIte]
  · have hne : ¬ (univ.filter fun i => f i = p).Nonempty := by
      rintro ⟨i, hi⟩
      simp only [mem_filter, mem_univ, true_and] at hi
      refine h ⟨⟨π.part i, π.part_mem.2 (mem_univ i)⟩, ?_⟩
      rw [he_apply]
      have hx := (π.nonempty_of_mem_parts (π.part_mem.2 (mem_univ i))).choose_spec
      have hrel := (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)).1 hx
      exact hrel.symm.trans hi
    simp only [h, hne, ↓reduceDIte, ↓reduceIte]

private noncomputable def botPartsEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ι ≃ {b // b ∈ (⊥ : Finpartition (univ : Finset ι)).parts} where
  toFun i := ⟨{i}, Finpartition.mem_bot_iff.2 ⟨i, mem_univ i, rfl⟩⟩
  invFun b := (Finpartition.mem_bot_iff.1 b.2).choose
  left_inv i :=
    singleton_injective
      (Finpartition.mem_bot_iff.1
        (Finpartition.mem_bot_iff.2 ⟨i, mem_univ i, rfl⟩)).choose_spec.2
  right_inv b := Subtype.ext (Finpartition.mem_bot_iff.1 b.2).choose_spec.2

private lemma eq_bot_of_not_card_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Finpartition (univ : Finset ι)) (h : ¬ π.parts.card < Fintype.card ι) :
    π = ⊥ := by
  have hle : π.parts.card ≤ Fintype.card ι := by
    simpa [card_univ] using π.card_parts_le_card
  have heq : π.parts.card = Fintype.card ι := le_antisymm hle (Nat.le_of_not_lt h)
  have hsum : ∑ b ∈ π.parts, b.card = π.parts.card := by
    rw [π.sum_card_parts, card_univ, heq]
  have haux : ∀ s : Finset (Finset ι), (∀ b ∈ s, 1 ≤ b.card) →
      s.card ≤ ∑ b ∈ s, b.card ∧ (∑ b ∈ s, b.card = s.card → ∀ b ∈ s, b.card = 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro hpos
      have ⟨hle, heq_s⟩ := ih fun c hc => hpos c (mem_insert_of_mem hc)
      have ha1 : 1 ≤ a.card := hpos a (mem_insert_self a s)
      rw [sum_insert ha, card_insert_of_notMem ha]
      refine ⟨by omega, fun hs b hb => ?_⟩
      rcases mem_insert.1 hb with rfl | hb'
      · omega
      · exact heq_s (by omega) b hb'
  have h1 : ∀ b ∈ π.parts, b.card = 1 :=
    (haux π.parts fun b hb => (π.nonempty_of_mem_parts hb).card_pos).2 hsum
  have hsub : π.parts ⊆ (⊥ : Finpartition (univ : Finset ι)).parts := by
    intro b hb
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (h1 b hb)
    exact Finpartition.mem_bot_iff.2 ⟨i, mem_univ i, hi.symm⟩
  have hcard : (⊥ : Finpartition (univ : Finset ι)).parts.card ≤ π.parts.card := by
    rw [Finpartition.card_bot, card_univ, heq]
  ext b
  exact by rw [Finset.eq_of_subset_of_card_le hsub hcard]

/-- If the sums over all maps vanish and so do the grouped sums for all partitions
except the finest one, the sum over embeddings vanishes. -/
theorem sum_embedding_eq_zero {ι P V A : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]
    [DecidableEq P] [AddCommGroup A] (Φ : (P → Option V) → A) (g : Finset ι → V)
    (h : ∑ f : ι → P,
        Φ (fun p =>
          if (univ.filter fun i => f i = p).Nonempty then
            some (g (univ.filter fun i => f i = p))
          else none) = 0)
    (hπ : ∀ π : Finpartition (univ : Finset ι), π.parts.card < Fintype.card ι →
      ∑ e : {b // b ∈ π.parts} ↪ P,
        Φ (fun p => if h : ∃ b, e b = p then some (g (Classical.choose h).1) else none) = 0) :
    ∑ e : ι ↪ P,
      Φ (fun p => if h : ∃ i, e i = p then some (g {Classical.choose h}) else none) = 0 := by
  rw [sum_fibres Φ g] at h
  rw [Finset.sum_eq_single (⊥ : Finpartition (univ : Finset ι))] at h
  · let embEq : ({b // b ∈ (⊥ : Finpartition (univ : Finset ι)).parts} ↪ P) ≃ (ι ↪ P) :=
      { toFun := fun e => (botPartsEquiv ι).toEmbedding.trans e
        invFun := fun e => (botPartsEquiv ι).symm.toEmbedding.trans e
        left_inv := fun e => DFunLike.ext _ _ fun b => by simp
        right_inv := fun e => DFunLike.ext _ _ fun i => by simp }
    rw [← h]
    symm
    refine Fintype.sum_equiv embEq _ _ fun e => ?_
    congr 1
    funext p
    have heq_ex : (∃ b, e b = p) ↔ ∃ i, embEq e i = p := by
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨(botPartsEquiv ι).symm b, by simpa [embEq] using hb⟩
      · rintro ⟨i, hi⟩
        exact ⟨botPartsEquiv ι i, by simpa [embEq] using hi⟩
    by_cases hx : ∃ b, e b = p
    · have hx' : ∃ i, embEq e i = p := heq_ex.1 hx
      simp only [hx, hx', ↓reduceDIte]
      have hspec : e (botPartsEquiv ι (Classical.choose hx')) = e (Classical.choose hx) :=
        (Classical.choose_spec hx').trans (Classical.choose_spec hx).symm
      have hbe : botPartsEquiv ι (Classical.choose hx') = Classical.choose hx :=
        e.injective hspec
      have hval : (Classical.choose hx).1 = {Classical.choose hx'} :=
        (congrArg Subtype.val hbe).symm
      rw [hval]
    · have hx' : ¬ ∃ i, embEq e i = p := mt heq_ex.2 hx
      simp only [hx, hx', ↓reduceDIte]
  · intro π _ hne
    exact hπ π (lt_of_not_ge fun hge => hne (eq_bot_of_not_card_lt π (not_lt.2 hge)))
  · intro habs
    exact absurd (mem_univ _) habs

end LehmerLim
