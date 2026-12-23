import Proofs.LehmerDen_Ext
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The jump functional on a background

The sum of the jump functional over all ways to put corrections into the slots reduces to its value
without corrections.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- The filling of the slots given by a placement and the choice of corrections. -/
noncomputable def fil {m : ℕ} (e : Fin m ↪ Fin k) (φ : Fin m → J) (u : Fin k) : Option J :=
  open Classical in if h : ∃ i, e i = u then some (φ (Classical.choose h)) else none

lemma fil_apply {m : ℕ} (e : Fin m ↪ Fin k) (φ : Fin m → J) (i : Fin m) :
    fil e φ (e i) = some (φ i) := by
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  unfold fil
  rw [dif_pos h, e.injective (Classical.choose_spec h)]

lemma fil_none {m : ℕ} (e : Fin m ↪ Fin k) (φ : Fin m → J) {u : Fin k} (h : ∀ i, e i ≠ u) :
    fil e φ u = none :=
  dif_neg fun ⟨i, hi⟩ => h i hi

lemma fil_map {m : ℕ} (e : Fin m ↪ Fin k) (φ : Fin m → J) (h : J → Lett) (u : Fin k) :
    (fil e φ u).map h = plc e (fun i => h (φ i)) u := by
  by_cases hu : ∃ i, e i = u
  · obtain ⟨i, rfl⟩ := hu
    rw [fil_apply, plc_apply]; rfl
  · push Not at hu
    rw [fil_none _ _ hu, plc_none _ _ hu]; rfl

/-- The occupied slots. -/
def occ (f : Fin k → Option J) : Finset (Fin k) := univ.filter fun u => f u ≠ none

lemma occ_fil {m : ℕ} (e : Fin m ↪ Fin k) (φ : Fin m → J) : occ (fil e φ) = univ.map e := by
  ext u
  simp only [occ, mem_filter, mem_univ, true_and, Finset.mem_map]
  by_cases hu : ∃ i, e i = u
  · obtain ⟨i, rfl⟩ := hu
    simp [fil_apply]
  · have h := hu
    push Not at hu
    simp [fil_none _ _ hu, h]

/-- The number of ways to describe a filling. -/
lemma card_fil (f : Fin k → Option J) (m : ℕ) (hf : (occ f).card = m) :
    (univ.filter fun x : (Fin m ↪ Fin k) × (Fin m → J) => fil x.1 x.2 = f).card = m.factorial := by
  classical
  have hsome : ∀ u : occ f, ∃ j, f u = some j := fun u =>
    Option.ne_none_iff_exists'.mp (mem_filter.mp u.2).2
  choose j hj using hsome
  let ε : (Fin m ≃ occ f) ≃ {x : (Fin m ↪ Fin k) × (Fin m → J) // fil x.1 x.2 = f} := by
    refine Equiv.ofBijective (fun e => ⟨(e.toEmbedding.trans (Function.Embedding.subtype _),
      fun i => j (e i)), ?_⟩) ⟨?_, ?_⟩
    · funext u
      by_cases hu : u ∈ occ f
      · have h1 : (e.toEmbedding.trans (Function.Embedding.subtype _)) (e.symm ⟨u, hu⟩) = u := by simp
        have h2 := fil_apply (e.toEmbedding.trans (Function.Embedding.subtype _))
          (fun i => j (e i)) (e.symm ⟨u, hu⟩)
        rw [h1] at h2
        rw [h2, hj ⟨u, hu⟩, Equiv.apply_symm_apply]
      · rw [fil_none _ _ fun i h => hu (by rw [← h]; exact (e i).2)]
        by_contra h
        exact hu (mem_filter.mpr ⟨mem_univ _, fun h' => h h'.symm⟩)
    · intro e e' h
      ext i
      have h1 := congrArg (fun x : {x : (Fin m ↪ Fin k) × (Fin m → J) // fil x.1 x.2 = f} =>
        ((x.1.1 i : Fin k) : ℕ)) h
      exact h1
    · rintro ⟨⟨e, φ⟩, h⟩
      have hocc : occ f = univ.map e := by rw [← h, occ_fil]
      have hmem : ∀ i, e i ∈ occ f := fun i => hocc ▸ mem_map_of_mem e (mem_univ i)
      refine ⟨Equiv.ofBijective (fun i => ⟨e i, hmem i⟩) ⟨fun i i' hi =>
        e.injective (congrArg Subtype.val hi), fun u => ?_⟩, ?_⟩
      · have h3 : u.1 ∈ univ.map e := by rw [← hocc]; exact u.2
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h3
        exact ⟨i, Subtype.ext hi⟩
      · refine Subtype.ext (Prod.ext (Function.Embedding.ext fun i => rfl) (funext fun i => ?_))
        have h1 := hj ⟨e i, hmem i⟩
        have h2 := fil_apply e φ i
        simp only at h h1 ⊢
        rw [h, h1] at h2
        exact Option.some_injective _ h2
  rw [← Fintype.card_subtype, ← Fintype.card_congr ε, Fintype.card_equiv (Fintype.equivOfCardEq
    (by simp [hf])), Fintype.card_fin]

/-- The value on a background. -/
theorem NO_background {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c) {N : ℕ} {yq : ℚ} {a b : ℕ}
    {lbl : Fin k → ℕ} (hlbl : Function.Injective lbl) (hN : ∀ i, lbl i < N) (ha : ∀ i, lbl i ≠ a)
    (hb : ∀ i, lbl i ≠ b) {z : ℕ → ℝ} (hv : Lvl z N yq a b) {θ : ℝ → ℂ} (hθ : BD θ) {h : J → Lett}
    (hg : ∀ i, GenP yq (h i).1 ∧ BD (h i).2 ∧ ∫ t in Set.Icc (0 : ℝ) 1, (h i).2 t = 0) :
    ∑ f : Fin k → Option J, NO c z N yq a b θ (fun u => (f u).map h) =
      NO c z N yq a b θ fun _ => none := by
  classical
  let F : (Fin k → Option J) → ℂ := fun f => NO c z N yq a b θ fun u => (f u).map h
  have hm : ∀ m, 0 < m → m ≤ k → ∑ f with (occ f).card = m, F f = 0 := by
    intro m h0 hmk
    have h1 : ∑ x : (Fin m ↪ Fin k) × (Fin m → J), F (fil x.1 x.2) = 0 := by
      rw [Fintype.sum_prod_type_right]
      refine sum_eq_zero fun φ _ => ?_
      have := SE_ext hc (ι := Fin m) (by simpa using h0) (lbl := fun i => lbl (Fin.castLE hmk i))
        (hlbl.comp (Fin.castLE_injective hmk)) (fun i => hN _) (fun i => ha _) (fun i => hb _) hv hθ
        (g := fun i => h (φ i)) fun i => hg _
      rw [← this]
      exact sum_congr rfl fun e _ => NO_congr c θ (fil_map e φ h)
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.filter fun f => (occ f).card = m)
      (g := fun x : (Fin m ↪ Fin k) × (Fin m → J) => fil x.1 x.2)
      fun x _ => mem_filter.mpr ⟨mem_univ _, by simp [occ_fil]⟩] at h1
    have h2 : ∑ f with (occ f).card = m, (m.factorial : ℂ) * F f = 0 := by
      rw [← h1]
      refine sum_congr rfl fun f hf => ?_
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const,
        card_fil f m (mem_filter.mp hf).2, nsmul_eq_mul]
    rw [← mul_sum] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast m.factorial_ne_zero)
  change ∑ f, F f = _
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (k + 1)) (g := fun f => (occ f).card)
    fun f _ => mem_range.mpr (Nat.lt_succ_of_le (card_finset_fin_le _)),
    sum_eq_single_of_mem 0 (mem_range.mpr k.succ_pos) fun m hm' h0 =>
      hm m (Nat.pos_of_ne_zero h0) (Nat.lt_succ_iff.mp (mem_range.mp hm'))]
  rw [sum_eq_single_of_mem (fun _ => none) (by simp [occ])]
  · rfl
  · intro f hf hne
    refine absurd (funext fun u => ?_) hne
    have h1 := card_eq_zero.mp (mem_filter.mp hf).2
    by_contra h2
    have : u ∈ occ f := mem_filter.mpr ⟨mem_univ _, h2⟩
    rw [h1] at this
    exact notMem_empty _ this

end LehmerLim
