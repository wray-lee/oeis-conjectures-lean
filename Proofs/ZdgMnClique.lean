import Proofs.ZdgMnOdd

/-!
# The order of the clique number of the zero-divisor graph of `M_n(F_q)`

For every `n` the clique number of the zero-divisor graph of the ring of `n x n` matrices over
`F_q` is at most `c_n q^(n^2/4)`, with `c_n` depending only on `n`. Together with the lower bound
for the chromatic number in `Proofs.ZdgMnOdd`, this shows that for every odd `n >= 3` the
chromatic number is not bounded by any multiple of the clique number.

Split a clique by the rank `r` of its members. At most one has `2r > n`. Members that are not
square-zero have pairwise distinct images. For square-zero members one counts the pairs
`(image, kernel)`: the pairs form a tournament under inclusion, and images carrying many kernels
must meet in large subspaces.
-/

namespace ZdgMnClique

open Matrix Finset Module ZdgPIR ZdgMnOdd
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

local notation "q" => Fintype.card F

theorem two_le : 2 ≤ q := Fintype.one_lt_card

theorem pow_le_qb (a : ℕ) : q ^ a ≤ qb F (a + 1) :=
  single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _) (self_mem_range_succ a)

theorem qb_le (a : ℕ) : qb F (a + 1) ≤ 2 * q ^ a := by
  induction a with
  | zero => simp [qb]
  | succ a ih =>
    have e : qb F (a + 1 + 1) = qb F (a + 1) + q ^ (a + 1) := by rw [qb, sum_range_succ, ← qb]
    have : q ^ a * 2 ≤ q ^ a * q := Nat.mul_le_mul_left _ two_le
    rw [← pow_succ] at this
    omega

/-- A crude bound for the number of `j`-dimensional subspaces. -/
theorem card_L_le (W : Type*) [AddCommGroup W] [Module F W] [Finite W] (j : ℕ) :
    (L F W j).card ≤ 2 ^ j * q ^ (j * (finrank F W - j)) := by
  induction j with
  | zero =>
    have one : L F W 0 = {⊥} := by
      ext U
      rw [mem_L, mem_singleton, Submodule.finrank_eq_zero]
    simp [one]
  | succ j ih =>
    rcases lt_or_ge (finrank F W) (j + 1) with h | h
    · have : L F W (j + 1) = ∅ := filter_eq_empty_iff.2 fun U _ hU => by
        have := U.finrank_le
        omega
      simp [this]
    obtain ⟨e, he⟩ : ∃ e, finrank F W = j + 1 + e := ⟨finrank F W - (j + 1), by omega⟩
    have dc : (L F W (j + 1)).card * qb F (j + 1) = (L F W j).card * qb F (e + 1) := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := L F W (j + 1)) (t := L F W j) fun Z Y => Y ≤ Z
      simp only [bipartiteAbove, bipartiteBelow] at this
      rw [sum_congr rfl fun Z hZ => card_under Z (mem_L.1 hZ), sum_const, smul_eq_mul] at this
      rw [this, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun Y hY => ?_
      rw [mem_L] at hY
      have := card_over (F := F) Y
      rw [hY] at this
      rw [this]
      congr 1
      omega
    have e1 : finrank F W - j = e + 1 := by omega
    have e2 : finrank F W - (j + 1) = e := by omega
    rw [e1] at ih
    rw [e2]
    refine Nat.le_of_mul_le_mul_right (c := q ^ j) ?_ (pow_pos (by have := two_le (F := F); omega) _)
    calc (L F W (j + 1)).card * q ^ j
        ≤ (L F W (j + 1)).card * qb F (j + 1) := Nat.mul_le_mul_left _ (pow_le_qb j)
      _ = (L F W j).card * qb F (e + 1) := dc
      _ ≤ (2 ^ j * q ^ (j * (e + 1))) * (2 * q ^ e) := Nat.mul_le_mul ih (qb_le e)
      _ = 2 ^ (j + 1) * q ^ ((j + 1) * e) * q ^ j := by ring

variable {W : Type*} [AddCommGroup W] [Module F W] [Finite W]

/-- Subspaces of a given dimension lying between `P` and `K`. -/
theorem card_between (P K : Submodule F W) (hPK : P ≤ K) (a b : ℕ)
    (hK : finrank F K = finrank F P + a + b) :
    ((L F W (finrank F P + a)).filter fun U => P ≤ U ∧ U ≤ K).card ≤ 2 ^ a * q ^ (a * b) := by
  set P' : Submodule F K := P.comap K.subtype with hP'
  have : Finite (K ⧸ P') := Finite.of_surjective _ P'.mkQ_surjective
  have dP : finrank F P' = finrank F P := (Submodule.comapSubtypeEquivOfLe hPK).finrank_eq
  have dQ : finrank F (K ⧸ P') = a + b := by
    have := P'.finrank_quotient_add_finrank
    omega
  have key : ∀ U : Submodule F W, P ≤ U → U ≤ K →
      ((U.comap K.subtype).map P'.mkQ).comap P'.mkQ = U.comap K.subtype := fun U h1 _ => by
    rw [Submodule.comap_map_mkQ, sup_eq_right.2 (Submodule.comap_mono h1)]
  have le : ((L F W (finrank F P + a)).filter fun U => P ≤ U ∧ U ≤ K).card
      ≤ (L F (K ⧸ P') a).card := by
    refine card_le_card_of_injOn (fun U => (U.comap K.subtype).map P'.mkQ) (fun U hU => ?_)
      fun U hU U' hU' e => ?_
    · rw [mem_coe, mem_filter, mem_L] at hU
      rw [mem_coe, mem_L]
      beta_reduce
      have h := finrank_comap_mkQ P' ((U.comap K.subtype).map P'.mkQ)
      rw [key U hU.2.1 hU.2.2, (Submodule.comapSubtypeEquivOfLe hU.2.2).finrank_eq, dP,
        hU.1] at h
      omega
    · rw [mem_coe, mem_filter] at hU hU'
      have := congrArg (Submodule.comap P'.mkQ) e
      rw [key U hU.2.1 hU.2.2, key U' hU'.2.1 hU'.2.2] at this
      have := congrArg (Submodule.map K.subtype) this
      rwa [Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.2 hU.2.2,
        inf_eq_right.2 hU'.2.2] at this
  refine le.trans ((card_L_le (F := F) _ a).trans_eq ?_)
  rw [dQ, Nat.add_sub_cancel_left]

theorem exists_le_dim (M : Submodule F W) {t : ℕ} (h : t ≤ finrank F M) :
    ∃ P : Submodule F W, P ≤ M ∧ finrank F P = t := by
  have li := (finBasis F M).linearIndependent.comp _ (Fin.castLE_injective h)
  refine ⟨(Submodule.span F (Set.range (finBasis F M ∘ Fin.castLE h))).map M.subtype,
    Submodule.map_subtype_le _ _, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card li, Fintype.card_fin]

set_option maxHeartbeats 1000000 in
/-- A family of pairs `U ≤ K`, `dim U = r`, `dim K = r + s` in a space of dimension `2r + s`, which
is a tournament under inclusion, has `O(q^(r s + s^2/4))` members. -/
theorem card_tournament (r s : ℕ) (hW : finrank F W = 2 * r + s)
    (S : Finset (Submodule F W × Submodule F W))
    (hS : ∀ p ∈ S, finrank F p.1 = r ∧ finrank F p.2 = r + s ∧ p.1 ≤ p.2)
    (ht : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → p'.1 ≤ p.2 ∨ p.1 ≤ p'.2) :
    S.card ≤ 2 * ((r + 1) * (2 ^ (r + s + 1) * q ^ (r * s + s ^ 2 / 4))) := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  have hq : 1 ≤ q := by have := two_le (F := F); omega
  set x : Submodule F W → ℕ := fun U => (S.filter fun p => p.1 = U).card with hx
  set B : ℕ → ℕ := fun d => if d ≤ s then 2 ^ (s - d) * q ^ ((s - d) * r) else 0 with hB
  have Banti : ∀ {d e}, d ≤ e → B e ≤ B d := fun {d e} h => by
    simp only [hB]
    split
    · rw [if_pos (by omega)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
        (Nat.pow_le_pow_right hq (Nat.mul_le_mul_right _ (by omega)))
    · exact Nat.zero_le _
  -- the number of second entries containing a given space of dimension `r + d`
  have over : ∀ (M : Submodule F W) (d : ℕ), finrank F M = r + d → ∀ T ⊆ S,
      Set.InjOn Prod.snd (T : Set (Submodule F W × Submodule F W)) →
      (∀ p ∈ T, M ≤ p.2) → T.card ≤ B d := fun M d hM T hT inj le => by
    rcases T.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · simp
    have dle : d ≤ s := by
      have := Submodule.finrank_mono (le p0 hp0)
      rw [hM, (hS p0 (hT hp0)).2.1] at this
      omega
    have h := card_between (F := F) M ⊤ le_top (s - d) r
      (by rw [finrank_top, hM, hW]; omega)
    have e : finrank F M + (s - d) = r + s := by omega
    rw [e] at h
    simp only [hB, if_pos dle]
    rw [← card_image_of_injOn inj]
    refine (card_le_card fun K hK => ?_).trans h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hK
    rw [mem_filter, mem_L]
    exact ⟨(hS p (hT hp)).2.1, le p hp, le_top⟩
  have sndinj : ∀ U : Submodule F W, Set.InjOn Prod.snd
      ((S.filter fun p => p.1 = U : Finset _) : Set (Submodule F W × Submodule F W)) :=
    fun U p hp p' hp' e => by
      rw [mem_coe, mem_filter] at hp hp'
      exact Prod.ext (hp.2.trans hp'.2.symm) e
  have xle : ∀ U : Submodule F W, finrank F U = r → x U ≤ B 0 := fun U hU => by
    refine over U 0 (by omega) _ (filter_subset _ _) (sndinj U) fun p hp => ?_
    rw [mem_filter] at hp
    exact hp.2 ▸ (hS p hp.1).2.2
  have pair : ∀ U U' : Submodule F W, finrank F U = r → U ≠ U' → ∀ d,
      finrank F (U ⊔ U' : Submodule F W) = r + d → x U * x U' ≤ B d * x U' + x U * B d := by
    intro U U' hU ne' d hd
    set A := S.filter fun p => p.1 = U with hA
    set A' := S.filter fun p => p.1 = U' with hA'
    have half : ∀ V V' : Submodule F W, V ⊔ V' = U ⊔ U' →
        ((S.filter fun p => p.1 = V).filter fun p => V' ≤ p.2).card ≤ B d := fun V V' e => by
      refine over (U ⊔ U') d hd _ ((filter_subset _ _).trans (filter_subset _ _))
        ((sndinj V).mono (coe_subset.2 (filter_subset _ _))) fun p hp => ?_
      rw [mem_filter, mem_filter] at hp
      rw [← e]
      exact sup_le (hp.1.2 ▸ (hS p hp.1.1).2.2) hp.2
    have cover : A ×ˢ A' ⊆ (A.filter fun p => U' ≤ p.2) ×ˢ A' ∪ A ×ˢ (A'.filter fun p => U ≤ p.2) := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_product.1 hz
      have a := mem_filter.1 h1
      have b := mem_filter.1 h2
      rw [mem_union, mem_product, mem_product]
      rcases ht z.1 a.1 z.2 b.1 (fun e => ne' (by rw [← a.2, ← b.2, e])) with h | h
      · exact Or.inl ⟨mem_filter.2 ⟨h1, b.2 ▸ h⟩, h2⟩
      · exact Or.inr ⟨h1, mem_filter.2 ⟨h2, a.2 ▸ h⟩⟩
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [card_product, card_product, card_product] at this
    exact this.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (half U U' rfl))
      (Nat.mul_le_mul_left _ (half U' U (sup_comm _ _))))
  have heavy : ∀ U U' : Submodule F W, finrank F U = r → finrank F U' = r → ∀ d, 2 * B d < x U → 2 * B d < x U' →
      r ≤ finrank F (U ⊓ U' : Submodule F W) + (d - 1) ∨ d = 0 := by
    intro U U' hU hU' d h h'
    rcases Nat.eq_zero_or_pos d with rfl | dp
    · exact Or.inr rfl
    left
    by_cases e : U = U'
    · subst e
      rw [inf_idem]
      omega
    by_contra c
    have hs := Submodule.finrank_sup_add_finrank_inf_eq U U'
    have m := Submodule.finrank_mono (inf_le_left : U ⊓ U' ≤ U)
    obtain ⟨d', hd'⟩ : ∃ d', finrank F (U ⊔ U' : Submodule F W) = r + d' :=
      ⟨finrank F (U ⊔ U' : Submodule F W) - r, by omega⟩
    have p := pair U U' hU e d' hd'
    have a : B d' ≤ B d := Banti (by omega)
    have h1 : B d' * x U' + x U * B d' ≤ B d * x U' + x U * B d :=
      Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_left _ a)
    have h2 : 2 * B d * x U' < x U * x U' := Nat.mul_lt_mul_of_pos_right h (by omega)
    have h3 : x U * (2 * B d) < x U * x U' := Nat.mul_lt_mul_of_pos_left h' (by omega)
    nlinarith [p.trans h1]
  -- some pair has at least half of the family below its second entry
  obtain ⟨p0, hp0, half⟩ : ∃ p ∈ S, S.card ≤ 2 * (S.filter fun p' => p'.1 ≤ p.2).card := by
    have tot : ∑ _p ∈ S, S.card ≤ ∑ p ∈ S, 2 * (S.filter fun p' => p'.1 ≤ p.2).card := by
      have swap := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := S)
        (fun p p' : Submodule F W × Submodule F W => p.1 ≤ p'.2)
      have ht' : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → p.1 ≤ p'.2 ∨ p'.1 ≤ p.2 :=
        fun p hp p' hp' e => (ht p hp p' hp' e).symm
      simp only [bipartiteAbove, bipartiteBelow] at swap
      have two : ∑ p ∈ S, 2 * (S.filter fun p' => p'.1 ≤ p.2).card
          = ∑ p ∈ S, ((S.filter fun p' => p.1 ≤ p'.2).card
              + (S.filter fun p' => p'.1 ≤ p.2).card) := by
        rw [sum_add_distrib, swap, ← mul_sum, two_mul]
      rw [two]
      refine sum_le_sum fun p hp => ?_
      refine le_trans (card_le_card fun p' hp' => ?_) (card_union_le _ _)
      rw [mem_union, mem_filter, mem_filter]
      by_cases e : p = p'
      · exact Or.inl ⟨hp', e ▸ (hS p hp).2.2⟩
      · exact (ht' p hp p' hp' e).imp (fun h => ⟨hp', h⟩) fun h => ⟨hp', h⟩
    exact exists_le_of_sum_le ne tot
  refine half.trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨hp1, hp2, -⟩ := hS p0 hp0
  set K := p0.2 with hK
  set A := (L F W r).filter fun U => U ≤ K with hA
  have split : (S.filter fun p' => p'.1 ≤ K).card = ∑ U ∈ A, x U := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)]
    · refine sum_congr rfl fun U hU => ?_
      rw [filter_filter]
      refine congrArg card (filter_congr fun p _ => ?_)
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.1 hU).2, h⟩⟩
    · intro p hp
      rw [mem_coe, mem_filter] at hp
      rw [mem_coe, mem_filter, mem_L]
      exact ⟨(hS p hp.1).1, hp.2⟩
  have ex : ∀ U : Submodule F W, ∃ i, i ≤ r ∧ (i = r ∨ 2 * B (i + 1) < x U) := fun U => ⟨r, le_rfl, Or.inl rfl⟩
  set lv : Submodule F W → ℕ := fun U => Nat.find (ex U) with hlv
  rw [split, ← sum_fiberwise_of_maps_to (g := lv) (t := range (r + 1)) fun U _ =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.find_spec (ex U)).1)]
  refine (sum_le_card_nsmul _ _ (2 ^ (r + s + 1) * q ^ (r * s + s ^ 2 / 4)) fun i hi => ?_).trans_eq
    (by rw [card_range, smul_eq_mul])
  have ir : i ≤ r := Nat.le_of_lt_succ (mem_range.1 hi)
  set Ai := A.filter fun U => lv U = i with hAi
  have up : ∀ U ∈ Ai, x U ≤ 2 * B i := fun U hU => by
    rw [mem_filter, mem_filter, mem_L] at hU
    rcases Nat.eq_zero_or_pos i with h0 | ip
    · subst h0
      exact (xle U hU.1.1).trans (by omega)
    have := Nat.find_min (ex U) (show i - 1 < Nat.find (ex U) by
      have e : Nat.find (ex U) = i := hU.2
      omega)
    rw [not_and, not_or] at this
    have h := (this (by omega)).2
    rw [Nat.sub_add_cancel ip] at h
    omega
  rcases Ai.eq_empty_or_nonempty with he | ⟨U0, hU0⟩
  · simp [he]
  rcases lt_or_ge s i with si | is
  · refine (sum_eq_zero fun U hU => ?_).le.trans (Nat.zero_le _)
    have := up U hU
    simp only [hB, if_neg (Nat.not_le.2 si)] at this
    omega
  have dim : ∀ U ∈ Ai, finrank F U = r ∧ U ≤ K := fun U hU => by
    rw [mem_filter, mem_filter, mem_L] at hU
    exact hU.1
  have meet : ∀ U ∈ Ai, r - i ≤ finrank F (U ⊓ U0 : Submodule F W) := fun U hU => by
    rcases ir.eq_or_lt with h | h
    · omega
    have big : ∀ V ∈ Ai, 2 * B (i + 1) < x V := fun V hV => by
      have e : Nat.find (ex V) = i := (mem_filter.1 hV).2
      have := (Nat.find_spec (ex V)).2
      rw [e] at this
      exact this.resolve_left h.ne
    rcases heavy U U0 (dim U hU).1 (dim U0 hU0).1 (i + 1) (big U hU) (big U0 hU0) with c | c
    · omega
    · omega
  have count : Ai.card ≤ (2 ^ (r - i) * q ^ ((r - i) * i)) * (2 ^ i * q ^ (i * s)) := by
    set Ps := (L F W (r - i)).filter fun P => P ≤ U0 with hPs
    have c1 : Ps.card ≤ 2 ^ (r - i) * q ^ ((r - i) * i) := by
      have h := card_between (F := F) ⊥ U0 bot_le (r - i) i
        (by rw [finrank_bot, (dim U0 hU0).1]; omega)
      rw [finrank_bot, Nat.zero_add] at h
      refine (card_le_card fun P hP => ?_).trans h
      rw [hPs, mem_filter] at hP
      rw [mem_filter]
      exact ⟨hP.1, bot_le, hP.2⟩
    have c2 : ∀ P ∈ Ps, ((L F W r).filter fun U => P ≤ U ∧ U ≤ K).card ≤ 2 ^ i * q ^ (i * s) := by
      intro P hP
      rw [hPs, mem_filter, mem_L] at hP
      have h := card_between (F := F) P K (hP.2.trans (dim U0 hU0).2) i s
        (by rw [hp2, hP.1]; omega)
      have e : finrank F P + i = r := by omega
      rwa [e] at h
    have cover : Ai ⊆ Ps.biUnion fun P => (L F W r).filter fun U => P ≤ U ∧ U ≤ K := fun U hU => by
      obtain ⟨P, le, d⟩ := exists_le_dim (F := F) (U ⊓ U0) (meet U hU)
      rw [mem_biUnion]
      refine ⟨P, ?_, ?_⟩
      · rw [hPs, mem_filter, mem_L]
        exact ⟨d, le.trans inf_le_right⟩
      · rw [mem_filter, mem_L]
        exact ⟨(dim U hU).1, le.trans inf_le_left, (dim U hU).2⟩
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    exact (sum_le_card_nsmul _ _ _ c2).trans (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ c1)
  have exps : (r - i) * i + i * s + (s - i) * r ≤ r * s + s ^ 2 / 4 := by
    obtain ⟨a, ha⟩ : ∃ a, r = i + a := ⟨r - i, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, s = i + b := ⟨s - i, by omega⟩
    have h4 : i * b ≤ s ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have := four_mul_le_sq_add i b
      rw [← hb] at this
      linarith
    have e1 : r - i = a := by omega
    have e2 : s - i = b := by omega
    rw [e1, e2]
    refine le_trans (le_of_eq ?_) (Nat.add_le_add_left h4 (r * s))
    rw [ha, hb]
    ring
  have Bi : B i = 2 ^ (s - i) * q ^ ((s - i) * r) := by simp only [hB, if_pos is]
  calc ∑ U ∈ Ai, x U ≤ Ai.card * (2 * B i) := (sum_le_card_nsmul _ _ _ up).trans_eq (smul_eq_mul _ _)
    _ ≤ (2 ^ (r - i) * q ^ ((r - i) * i)) * (2 ^ i * q ^ (i * s)) * (2 * B i) :=
        Nat.mul_le_mul_right _ count
    _ = 2 ^ ((r - i) + i + (s - i) + 1) * q ^ ((r - i) * i + i * s + (s - i) * r) := by
        rw [Bi]
        ring
    _ ≤ 2 ^ (r + s + 1) * q ^ (r * s + s ^ 2 / 4) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hq exps)

section Matrices

variable {n : ℕ}

local notation "V" => (Fin n → F)
local notation "Mat" => Matrix (Fin n) (Fin n) F

/-- The image of a matrix. -/
def im (x : Mat) : Submodule F V := LinearMap.range x.mulVecLin

/-- The kernel of a matrix. -/
def kr (x : Mat) : Submodule F V := LinearMap.ker x.mulVecLin

theorem mul_eq_zero' (x y : Mat) : x * y = 0 ↔ im y ≤ kr x := by
  rw [im, kr, LinearMap.range_le_ker_iff, ← mulVecLin_mul]
  exact (LinearEquiv.map_eq_zero_iff (Matrix.toLin' (R := F) (m := Fin n) (n := Fin n))).symm

theorem dim_im_kr (x : Mat) : finrank F (im x) + finrank F (kr x) = n := by
  have := x.mulVecLin.finrank_range_add_finrank_ker
  rwa [finrank_fin_fun] at this

/-- At most `q^(r^2)` matrices have a given image of dimension `r` and a given kernel. -/
theorem card_fiber {r : ℕ} (T : Finset Mat) (U K : Submodule F V) (hU : finrank F U = r)
    (hK : finrank F K + r = n) (h : ∀ x ∈ T, im x = U ∧ kr x = K) : T.card ≤ q ^ (r * r) := by
  have : Finite (V ⧸ K) := Finite.of_surjective _ K.mkQ_surjective
  have : Finite ((V ⧸ K) →ₗ[F] U) :=
    Finite.of_injective (fun f => (f : (V ⧸ K) → U)) DFunLike.coe_injective
  have : Fintype ((V ⧸ K) →ₗ[F] U) := Fintype.ofFinite _
  have dq : finrank F (V ⧸ K) = r := by
    have := K.finrank_quotient_add_finrank
    rw [finrank_fin_fun] at this
    omega
  have c : Fintype.card ((V ⧸ K) →ₗ[F] U) = q ^ (r * r) := by
    rw [Module.card_eq_pow_finrank (K := F), Module.finrank_linearMap, dq, hU]
  have lift : ∀ x : T, ∃ f : (V ⧸ K) →ₗ[F] U, ∀ v, (f (K.mkQ v) : V) = x.1.mulVecLin v := by
    intro x
    obtain ⟨h1, h2⟩ := h x.1 x.2
    have le : K ≤ LinearMap.ker x.1.mulVecLin := h2.ge
    have mem : ∀ w, K.liftQ x.1.mulVecLin le w ∈ U := fun w => by
      obtain ⟨v, rfl⟩ := K.mkQ_surjective w
      rw [← h1]
      exact ⟨v, rfl⟩
    exact ⟨(K.liftQ x.1.mulVecLin le).codRestrict U mem, fun v => rfl⟩
  choose f hf using lift
  have inj : Function.Injective f := fun a b e => Subtype.ext <| by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    change a.1.mulVecLin v = b.1.mulVecLin v
    rw [← hf a v, ← hf b v, e]
  have := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe, c] at this

/-- The constant in the clique bound. -/
def cst (n : ℕ) : ℕ := (n + 1) * (2 * ((n + 2) * 2 ^ (n + 1)) + 2 ^ (n + 1) + 1)

/-- Square-zero members of rank `r`. -/
theorem card_sqzero (T : Finset Mat) (r : ℕ) (hr : 2 * r ≤ n)
    (hT : ∀ x ∈ T, finrank F (im x) = r ∧ x * x = 0)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x * y = 0 ∨ y * x = 0) :
    T.card ≤ 2 * ((n + 2) * 2 ^ (n + 1)) * q ^ (n ^ 2 / 4) := by
  have hq : 1 ≤ q := by have := two_le (F := F); omega
  obtain ⟨s, hs⟩ : ∃ s, n = 2 * r + s := ⟨n - 2 * r, by omega⟩
  set fl : Mat → Submodule F V × Submodule F V := fun x => (im x, kr x) with hfl
  set S := T.image fl with hS
  have dims : ∀ x ∈ T, finrank F (kr x) = r + s := fun x hx => by
    have := dim_im_kr x
    have := (hT x hx).1
    omega
  have fib : ∀ p ∈ S, (T.filter fun x => fl x = p).card ≤ q ^ (r * r) := fun p hp => by
    obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hp
    refine card_fiber _ (im x0) (kr x0) (hT x0 hx0).1 (by rw [dims x0 hx0]; omega) fun x hx => ?_
    rw [mem_filter] at hx
    exact Prod.mk.inj hx.2
  have tm := card_tournament (F := F) (W := V) r s (by rw [finrank_fin_fun]; exact hs) S
    (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      exact ⟨(hT x hx).1, dims x hx, (mul_eq_zero' _ _).1 (hT x hx).2⟩)
    fun p hp p' hp' ne => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hp'
      rcases hc x hx y hy (fun e => ne (by rw [e])) with h | h
      · exact Or.inl ((mul_eq_zero' _ _).1 h)
      · exact Or.inr ((mul_eq_zero' _ _).1 h)
  have le : T.card ≤ q ^ (r * r) * S.card :=
    card_le_mul_card_image (f := fl) T _ fib
  have ex : r * r + (r * s + s ^ 2 / 4) = n ^ 2 / 4 := by
    have : n ^ 2 = s ^ 2 + (r * r + r * s) * 4 := by rw [hs]; ring
    rw [this, Nat.add_mul_div_right _ _ (by omega : 0 < 4)]
    omega
  refine le.trans ((Nat.mul_le_mul_left _ tm).trans ?_)
  have a : (r + 1) * 2 ^ (r + s + 1) ≤ (n + 2) * 2 ^ (n + 1) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  calc q ^ (r * r) * (2 * ((r + 1) * (2 ^ (r + s + 1) * q ^ (r * s + s ^ 2 / 4))))
      = 2 * ((r + 1) * 2 ^ (r + s + 1)) * (q ^ (r * r) * q ^ (r * s + s ^ 2 / 4)) := by ring
    _ ≤ 2 * ((n + 2) * 2 ^ (n + 1)) * q ^ (n ^ 2 / 4) := by
        rw [← pow_add, ex]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)

/-- Members of rank `r` that are not square-zero. -/
theorem card_nonsqzero (T : Finset Mat) (r : ℕ) (hr : 2 * r ≤ n)
    (hT : ∀ x ∈ T, finrank F (im x) = r ∧ x * x ≠ 0)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x * y = 0 ∨ y * x = 0) :
    T.card ≤ (2 ^ (n + 1) + 1) * q ^ (n ^ 2 / 4) := by
  have hq : 1 ≤ q := by have := two_le (F := F); omega
  have one : 1 ≤ q ^ (n ^ 2 / 4) := Nat.one_le_pow _ _ hq
  rcases T.eq_empty_or_nonempty with rfl | ⟨x0, h0⟩
  · simp
  obtain ⟨s, hs⟩ : ∃ s, n = 2 * r + s := ⟨n - 2 * r, by omega⟩
  have dims : ∀ x ∈ T, finrank F (kr x) = r + s := fun x hx => by
    have := dim_im_kr x
    have := (hT x hx).1
    omega
  have nz : ∀ x ∈ T, ¬ im x ≤ kr x := fun x hx h => (hT x hx).2 ((mul_eq_zero' _ _).2 h)
  have iinj : Set.InjOn (fun x : Mat => im x) T := fun x hx y hy (e : im x = im y) => by
    by_contra ne
    rcases hc x hx y hy ne with h | h <;> rw [mul_eq_zero'] at h
    · exact nz x hx (e ▸ h)
    · exact nz y hy (e ▸ h)
  have kinj : Set.InjOn (fun x : Mat => kr x) T := fun x hx y hy (e : kr x = kr y) => by
    by_contra ne
    rcases hc x hx y hy ne with h | h <;> rw [mul_eq_zero'] at h
    · exact nz y hy (e ▸ h)
    · exact nz x hx (e.symm ▸ h)
  set A := T.filter fun y => im y ≤ kr x0 with hA
  set B := T.filter fun y => im x0 ≤ kr y with hB
  have cover : T ⊆ insert x0 (A ∪ B) := fun y hy => by
    rw [mem_insert, mem_union, mem_filter, mem_filter]
    by_cases e : y = x0
    · exact Or.inl e
    rcases hc x0 h0 y hy (Ne.symm e) with h | h <;> rw [mul_eq_zero'] at h
    · exact Or.inr (Or.inl ⟨hy, h⟩)
    · exact Or.inr (Or.inr ⟨hy, h⟩)
  have rs : r * s ≤ n ^ 2 / 4 := by
    have : n ^ 2 = s ^ 2 + (r * r + r * s) * 4 := by rw [hs]; ring
    rw [this, Nat.add_mul_div_right _ _ (by omega : 0 < 4)]
    omega
  have cA : A.card ≤ 2 ^ r * q ^ (r * s) := by
    have h := card_between (F := F) (⊥ : Submodule F V) (kr x0) bot_le r s
      (by rw [finrank_bot, dims x0 h0]; omega)
    rw [finrank_bot, Nat.zero_add] at h
    rw [← card_image_of_injOn (iinj.mono (coe_subset.2 (filter_subset _ T)))]
    refine (card_le_card fun U hU => ?_).trans h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hU
    rw [mem_filter] at hy
    rw [mem_filter, mem_L]
    exact ⟨(hT y hy.1).1, bot_le, hy.2⟩
  have cB : B.card ≤ 2 ^ s * q ^ (s * r) := by
    have h := card_between (F := F) (im x0) (⊤ : Submodule F V) le_top s r
      (by rw [finrank_top, finrank_fin_fun, (hT x0 h0).1]; omega)
    rw [(hT x0 h0).1] at h
    rw [← card_image_of_injOn (kinj.mono (coe_subset.2 (filter_subset _ T)))]
    refine (card_le_card fun K hK => ?_).trans h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hK
    rw [mem_filter] at hy
    rw [mem_filter, mem_L]
    exact ⟨dims y hy.1, hy.2, le_top⟩
  have total : T.card ≤ A.card + B.card + 1 :=
    (card_le_card cover).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) 1))
  have a : 2 ^ r * q ^ (r * s) ≤ 2 ^ n * q ^ (n ^ 2 / 4) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hq rs)
  have b : 2 ^ s * q ^ (s * r) ≤ 2 ^ n * q ^ (n ^ 2 / 4) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right hq (Nat.mul_comm r s ▸ rs))
  have e : (2 ^ (n + 1) + 1) * q ^ (n ^ 2 / 4)
      = 2 ^ n * q ^ (n ^ 2 / 4) + 2 ^ n * q ^ (n ^ 2 / 4) + q ^ (n ^ 2 / 4) := by ring
  omega

/-- The clique number of the zero-divisor graph of `M_n(F_q)` is `O(q^(n^2/4))`. -/
theorem cliqueNum_le : (zdg Mat).cliqueNum ≤ cst n * q ^ (n ^ 2 / 4) := by
  have hq : 1 ≤ q := by have := two_le (F := F); omega
  have : Fintype {x : Mat // IsVertex x} := Fintype.ofFinite _
  obtain ⟨t, ht⟩ := (zdg Mat).exists_isNClique_cliqueNum
  rw [← ht.card_eq]
  set T : Finset Mat := t.image Subtype.val with hTdef
  have cT : T.card = t.card := card_image_of_injective _ Subtype.val_injective
  rw [← cT]
  have hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x * y = 0 ∨ y * x = 0 := fun x hx y hy ne => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    exact (ht.isClique ha hb fun e => ne (congrArg Subtype.val e)).2
  set rk : Mat → ℕ := fun x => finrank F (im x) with hrk
  have rkle : ∀ x, rk x ≤ n := fun x => by
    have := dim_im_kr x
    simp only [hrk]
    omega
  set big : ℕ := (2 * ((n + 2) * 2 ^ (n + 1)) + 2 ^ (n + 1) + 1) * q ^ (n ^ 2 / 4) with hbig
  have one : 1 ≤ q ^ (n ^ 2 / 4) := Nat.one_le_pow _ _ hq
  have small : ∀ r, 2 * r ≤ n → (T.filter fun x => rk x = r).card ≤ big := fun r hr => by
    set A := T.filter fun x => rk x = r with hA
    have sub : ∀ x ∈ A, x ∈ T ∧ finrank F (im x) = r := fun x hx => mem_filter.1 hx
    rw [← card_filter_add_card_filter_not (s := A) fun x => x * x = 0]
    have c1 := card_sqzero (F := F) (A.filter fun x => x * x = 0) r hr
      (fun x hx => ⟨(sub x (mem_filter.1 hx).1).2, (mem_filter.1 hx).2⟩)
      fun x hx y hy => hc x (sub x (mem_filter.1 hx).1).1 y (sub y (mem_filter.1 hy).1).1
    have c2 := card_nonsqzero (F := F) (A.filter fun x => ¬ x * x = 0) r hr
      (fun x hx => ⟨(sub x (mem_filter.1 hx).1).2, (mem_filter.1 hx).2⟩)
      fun x hx y hy => hc x (sub x (mem_filter.1 hx).1).1 y (sub y (mem_filter.1 hy).1).1
    refine (Nat.add_le_add c1 c2).trans_eq ?_
    rw [hbig]
    ring
  have high : (T.filter fun x => ¬ 2 * rk x ≤ n).card ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    rw [mem_filter] at hx hy
    by_contra ne
    have key : ∀ a b : Mat, a * b = 0 → rk a + rk b ≤ n := fun a b h => by
      have := Submodule.finrank_mono ((mul_eq_zero' a b).1 h)
      have := dim_im_kr a
      simp only [hrk]
      omega
    rcases hc x hx.1 y hy.1 ne with h | h
    · have := key _ _ h
      omega
    · have := key _ _ h
      omega
  have low : (T.filter fun x => 2 * rk x ≤ n).card ≤ n * big := by
    have cover : (T.filter fun x => 2 * rk x ≤ n)
        ⊆ (range n).biUnion fun r => T.filter fun x => rk x = r ∧ 2 * r ≤ n := fun x hx => by
      rw [mem_filter] at hx
      rw [mem_biUnion]
      refine ⟨rk x, mem_range.2 ?_, mem_filter.2 ⟨hx.1, rfl, hx.2⟩⟩
      have := rkle x
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hx.1
        exact absurd (by subst h0; exact Subsingleton.elim _ _) a.2.1
      · omega
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ big fun r _ => ?_).trans_eq (by rw [card_range, smul_eq_mul])
    by_cases hr : 2 * r ≤ n
    · refine (card_le_card fun x hx => ?_).trans (small r hr)
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    · simp [hr]
  rw [← card_filter_add_card_filter_not (s := T) fun x => 2 * rk x ≤ n]
  refine (Nat.add_le_add low high).trans ?_
  have : cst n * q ^ (n ^ 2 / 4) = n * big + big := by
    rw [cst, hbig]
    ring
  have : 1 ≤ big := le_trans one (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  omega

/-- The block matrices `[[0, B], [0, 0]]` show that the order `q^(n^2/4)` is attained. -/
theorem le_cliqueNum : q ^ (n ^ 2 / 4) - 1 ≤ (zdg Mat).cliqueNum := by
  have : Fintype {x : Mat // IsVertex x} := Fintype.ofFinite _
  obtain ⟨a, b, hab, e⟩ : ∃ a b : ℕ, a + b = n ∧ n ^ 2 / 4 = a * b := by
    refine ⟨n / 2, n - n / 2, by omega, ?_⟩
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have h : (2 * m) ^ 2 = m * m * 4 := by ring
      rw [h, Nat.mul_div_cancel _ (by omega), show 2 * m / 2 = m by omega,
        show 2 * m - m = m by omega]
    · have h : (2 * m + 1) ^ 2 = 1 + m * (m + 1) * 4 := by ring
      rw [h, Nat.add_mul_div_right _ _ (by omega : 0 < 4), show (2 * m + 1) / 2 = m by omega,
        show 2 * m + 1 - m = m + 1 by omega]
      omega
  set f : Matrix (Fin a) (Fin b) F → Mat := fun B i j =>
    if h : (i : ℕ) < a ∧ a ≤ (j : ℕ) then B ⟨i, h.1⟩ ⟨j - a, by omega⟩ else 0 with hf
  have zero : ∀ B C, f B * f C = 0 := fun B C => by
    refine Matrix.ext fun i j => ?_
    show ∑ l, f B i l * f C l j = 0
    refine sum_eq_zero fun l _ => ?_
    by_cases h : a ≤ (l : ℕ)
    · have : f C l j = 0 := dif_neg (by omega)
      rw [this, mul_zero]
    · have : f B i l = 0 := dif_neg (by omega)
      rw [this, zero_mul]
  have inj : Function.Injective f := fun B C h => by
    ext i j
    have hi : (i : ℕ) < n := by omega
    have hj : a + (j : ℕ) < n := by omega
    have := congrFun (congrFun h ⟨i, hi⟩) ⟨a + j, hj⟩
    simp only [hf] at this
    rw [dif_pos ⟨i.2, Nat.le_add_right _ _⟩, dif_pos ⟨i.2, Nat.le_add_right _ _⟩] at this
    simpa using this
  have f0 : f 0 = 0 := by
    ext i j
    simp [hf]
  have vert : ∀ B : {B : Matrix (Fin a) (Fin b) F // B ≠ 0}, IsVertex (f B.1) := fun B => by
    have ne : f B.1 ≠ 0 := fun h => B.2 (inj (h.trans f0.symm))
    exact ⟨ne, _, ne, Or.inl (zero _ _)⟩
  set g : {B : Matrix (Fin a) (Fin b) F // B ≠ 0} → {x : Mat // IsVertex x} :=
    fun B => ⟨f B.1, vert B⟩ with hg
  have ginj : Function.Injective g := fun B C h =>
    Subtype.ext (inj (congrArg Subtype.val h))
  have cl : (zdg Mat).IsClique ((univ.image g : Finset _) : Set {x : Mat // IsVertex x}) := by
    intro x hx y hy ne
    obtain ⟨B, -, rfl⟩ := mem_image.1 hx
    obtain ⟨C, -, rfl⟩ := mem_image.1 hy
    exact ⟨ne, Or.inl (zero _ _)⟩
  have := cl.card_le_cliqueNum
  rw [card_image_of_injective _ ginj, card_univ, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at this
  have c : Fintype.card (Matrix (Fin a) (Fin b) F) = q ^ (a * b) := by
    rw [Module.card_eq_pow_finrank (K := F), Module.finrank_matrix]
    simp
  rwa [c, ← e] at this

end Matrices

/-- For odd `n = 2k+1 >= 3` the chromatic number of the zero-divisor graph of `M_n(F_q)` is not
bounded by any fixed multiple of its clique number. -/
theorem mul_cliqueNum_lt_chromaticNumber (k : ℕ) (hk : 1 ≤ k) (C : ℕ)
    (hC : (3 * 2 ^ k * C * cst (2 * k + 1)) ^ 2 < q) :
    ((C * (zdg (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) F)).cliqueNum : ℕ) : ℕ∞)
      < (zdg (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) F)).chromaticNumber := by
  have hq : 2 ≤ q := two_le
  obtain ⟨c, hc, h⟩ := le_chromaticNumber (F := F) hk
  rw [hc, Nat.cast_lt]
  have om := cliqueNum_le (F := F) (n := 2 * k + 1)
  have ex : (2 * k + 1) ^ 2 / 4 = k * k + k := by
    have : (2 * k + 1) ^ 2 = 1 + (k * k + k) * 4 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by omega : 0 < 4)]
    omega
  rw [ex] at om
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have gl : q ^ ((j + 1) * (j + 1)) ≤ 2 ^ (j + 1) * Nat.card (GL (Fin (j + 1)) F) := by
    rw [Matrix.card_GL_field]
    have each : ∀ i : Fin (j + 1), q ^ (j + 1) ≤ 2 * (q ^ (j + 1) - q ^ (i : ℕ)) := fun i => by
      have a : q ^ (i : ℕ) ≤ q ^ j := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ i.2)
      have b : q ^ j * 2 ≤ q ^ (j + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hq
      omega
    have := prod_le_prod' (s := univ) fun i (_ : i ∈ univ) => each i
    rwa [prod_const, card_univ, Fintype.card_fin, ← pow_mul, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin] at this
  set g := Nat.card (GL (Fin (j + 1)) F)
  set w := (zdg (Matrix (Fin (2 * (j + 1) + 1)) (Fin (2 * (j + 1) + 1)) F)).cliqueNum
  set t : ℝ := Real.sqrt q with ht
  have t2 : t ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have t1 : 1 ≤ t := by
    rw [ht, Real.one_le_sqrt]
    exact_mod_cast le_trans (by omega : 1 ≤ 2) hq
  have big : ((3 * 2 ^ (j + 1) * C * cst (2 * (j + 1) + 1) : ℕ) : ℝ) < t := by
    rw [ht, Real.lt_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hC
  set D : ℝ := (q : ℝ) ^ j with hD
  have D1 : 1 ≤ D := one_le_pow₀ (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hq)
  have qk : (qb F (j + 1) : ℝ) ≤ 2 * D := by
    rw [hD]
    exact_mod_cast qb_le (F := F) j
  have qk1 : D * q ≤ (qb F (j + 1 + 1) : ℝ) := by
    rw [hD, ← pow_succ]
    exact_mod_cast pow_le_qb (F := F) (j + 1)
  set E : ℝ := (q : ℝ) ^ ((j + 1) * (j + 1) + (j + 1)) with hE
  have E0 : 0 < E := pow_pos (by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hq) _
  have main : E * (D * q) ≤ 2 ^ (j + 1) * ((qb F (j + 1 + 1) : ℝ) ^ 2 * g) := by
    have e : E * (D * q) = (q : ℝ) ^ ((j + 1) * (j + 1)) * (D * q) ^ 2 := by
      rw [hE, hD]
      ring
    have gl' : (q : ℝ) ^ ((j + 1) * (j + 1)) ≤ 2 ^ (j + 1) * g := by exact_mod_cast gl
    rw [e]
    refine (mul_le_mul gl' (pow_le_pow_left₀ (by positivity) qk1 2) (by positivity)
      (by positivity)).trans_eq ?_
    ring
  have den : 1 + t * (qb F (j + 1) : ℝ) ≤ 3 * (t * D) := by
    have a : t * (qb F (j + 1) : ℝ) ≤ t * (2 * D) :=
      mul_le_mul_of_nonneg_left qk (by linarith)
    have b : 1 ≤ t * D := one_le_mul_of_one_le_of_one_le t1 D1
    linarith
  have low : E * t ≤ 3 * 2 ^ (j + 1) * c := by
    have h1 := main.trans (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left den (Nat.cast_nonneg c))) (by positivity))
    have e : E * (D * q) = (E * t) * (t * D) := by
      rw [← t2]
      ring
    have e' : (2 : ℝ) ^ (j + 1) * (c * (3 * (t * D))) = (3 * 2 ^ (j + 1) * c) * (t * D) := by ring
    rw [e, e'] at h1
    exact le_of_mul_le_mul_right h1 (mul_pos (by linarith) (by linarith))
  have om' : (w : ℝ) ≤ cst (2 * (j + 1) + 1) * E := by
    rw [hE]
    exact_mod_cast om
  have : (3 * 2 ^ (j + 1) : ℝ) * (C * w) < 3 * 2 ^ (j + 1) * c := by
    refine lt_of_lt_of_le ?_ low
    calc (3 * 2 ^ (j + 1) : ℝ) * (C * w)
        ≤ 3 * 2 ^ (j + 1) * (C * (cst (2 * (j + 1) + 1) * E)) := by gcongr
      _ = E * ((3 * 2 ^ (j + 1) * C * cst (2 * (j + 1) + 1) : ℕ) : ℝ) := by
          push_cast
          ring
      _ < E * t := mul_lt_mul_of_pos_left big E0
  exact_mod_cast lt_of_mul_lt_mul_left this (by positivity)

end ZdgMnClique
