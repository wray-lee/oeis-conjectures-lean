import Proofs.ZdgOdd

/-!
# The chromatic number of `Γ(M₂(R))` for a finite commutative principal ideal ring

Let `R` be a finite product of finite commutative chain rings with residue fields of order `qᵢ` and
nilpotency indices `tᵢ`. The zero-divisor graph of `M₂(R)` has chromatic number
`∏ μᵢ - 1 + ∑_{tᵢ odd} sp (qᵢ + 1)`, where `μᵢ = qᵢ ^ (2 tᵢ)` if `tᵢ` is even,
`μᵢ = qᵢ ^ (2 tᵢ - 1)` if `tᵢ` is odd, and `sp n` is the least `k` with `n ≤ k.choose (k / 2)`.
Its clique number is `∏ μᵢ - 1 + 2 #{i | tᵢ odd}`, so it is weakly perfect exactly when every
`tᵢ` is even.
-/

namespace ZdgProd

open Matrix Finset ZdgChain ZdgPIR ZdgEven ZdgOdd
open scoped Classical

universe u

local notation "M₂" => Matrix (Fin 2) (Fin 2)

/-- The number of extra colours of a factor. -/
noncomputable def σ (t q : ℕ) : ℕ := if Even t then 0 else ZdgEven.sp (q + 1)

section Local

variable {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}

theorem mm_even (s : ℕ) : mm 2 q (2 * s) = q ^ (4 * s) := by
  rw [mm, if_pos (even_two_mul s), show 2 ^ 2 * (2 * s / 2) = 4 * s by omega]

theorem mm_odd (s : ℕ) : mm 2 q (2 * s + 1) = q ^ (4 * s + 1) := by
  rw [mm, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one s)),
    show 2 ^ 2 * ((2 * s + 1) / 2) = 4 * s by omega, pow_succ']
  rfl

/-- A colouring of one factor whose extra colours are only used on elements with nonzero square. -/
theorem local_colouring (h : Chain π t q) :
    ∃ col : M₂ R → Fin (mm 2 q t) ⊕ Fin (σ t q),
      (∀ x y, x ≠ y → x * y = 0 → col x ≠ col y) ∧ ∀ x w, col x = .inr w → x * x ≠ 0 := by
  have hq := h.two_le
  have ht := h.one_le
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · obtain ⟨col, hc⟩ := colour_chain h (s := s) (by omega) rfl
    refine ⟨fun x => .inl (finCongr (mm_even s).symm (col x)), fun x y ne z e => ?_, fun x w e => ?_⟩
    · exact hc x y ne (.inl z) ((finCongr _).injective (Sum.inl.inj e))
    · exact absurd e (by simp)
  · obtain ⟨col, proper, extra⟩ := exists_colouring h
    have c1 : Fintype.card (box π (s + 1) ⊕ Fin ((q - 1) * q ^ (4 * s)))
        = mm 2 q (2 * s + 1) := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, card_box h (by omega),
        show 2 * s + 1 - (s + 1) = s by omega, mm_odd, pow_succ,
        show q ^ (4 * s) * q = (1 + (q - 1)) * q ^ (4 * s) by
          rw [show 1 + (q - 1) = q by omega, mul_comm], add_mul, one_mul]
    have c2 : ZdgEven.sp (q + 1) = σ (2 * s + 1) q := by
      rw [σ, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one s))]
    set e1 := Fintype.equivFinOfCardEq c1
    set e2 := finCongr c2
    refine ⟨fun x => Sum.map e1 e2 (col x), fun x y ne z k => ?_, fun x w k => ?_⟩
    · exact proper x y ne z (Sum.map_injective.2 ⟨e1.injective, e2.injective⟩ k)
    · dsimp only at k
      rcases hx : col x with a | a
      · rw [hx] at k
        simp at k
      · exact extra x a hx

/-- A square-zero set of size `μ` and, for any colouring, enough colours next to it. -/
theorem local_lower (h : Chain π t q) {κ : Type*} [Finite κ] [DecidableEq κ] (c : M₂ R → κ)
    (proper : ∀ x y : M₂ R, x ≠ 0 → y ≠ 0 → x ≠ y → x * y = 0 → c x ≠ c y) :
    ∃ Z E : Finset (M₂ R), Z.card = mm 2 q t ∧ (0 : M₂ R) ∈ Z ∧ (∀ x ∈ Z, ∀ y ∈ Z, x * y = 0) ∧
      (∀ x ∈ E, x * x ≠ 0 ∧ ∀ z ∈ Z, x * z = 0 ∨ z * x = 0) ∧ σ t q ≤ (E.image c).card := by
  have := Fintype.ofFinite κ
  have hq := h.two_le
  have ht := h.one_le
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · refine ⟨box π s, ∅, ?_, mem_box.2 fun i j => by simp, fun x hx y hy => ?_, by simp,
      by simp [σ]⟩
    · rw [card_box h (by omega), mm_even, show 2 * s - s = s by omega]
    · exact mul_high h (mem_box.1 hx) (mem_box.1 hy) (by omega)
  have := isMax h
  have cP : Fintype.card (ZdgChi.Pt (Res π)) = q + 1 := by rw [ZdgChi.card_pt, card_res h]
  set e : ZdgChi.Pt (Res π) → ZdgChi.Pt (Res π) → M₂ R := fun a b =>
    π ^ s • lift (ZdgChi.mat (a, b, 1)) with he
  have ec : ∀ a b a' b', e a b * e a' b' = 0 ↔ b' = a := fun a b a' b' => by
    simp only [he]
    rw [mul_level h, red_lift, red_lift, ZdgChi.mat_mul]
  have esq : ∀ a b, a ≠ b → e a b * e a b ≠ 0 := fun a b ab k => ab ((ec _ _ _ _).1 k).symm
  have e0 : ∀ a b, a ≠ b → e a b ≠ 0 := fun a b ab k => esq a b ab (by rw [k, mul_zero])
  set U := box π (s + 1) with hU
  have Ud : ∀ x ∈ U, Dv π (s + 1) x := fun x hx => mem_box.1 hx
  have cU : U.card = q ^ (4 * s) := by
    rw [hU, card_box h (by omega), show 2 * s + 1 - (s + 1) = s by omega]
  have Lr : ∀ p, ∀ x ∈ loopsAt π s p, ∃ Y μ, x = π ^ s • Y ∧ red π Y = ZdgChi.mat (p, p, μ) :=
    fun p x hx => mem_loopsAt.1 hx
  have cL : ∀ p, (loopsAt π s p).card = (q - 1) * q ^ (4 * s) := by
    intro p
    refine le_antisymm (card_loopsAt_le h p) ?_
    have mem : ∀ z ∈ (univ : Finset (Res π)ˣ) ×ˢ box π (s + 1),
        π ^ s • lift (ZdgChi.mat (p, p, z.1)) + z.2 ∈ loopsAt π s p := by
      rintro ⟨μ, w⟩ hz
      obtain ⟨W, rfl⟩ := Dv.smul_rep (mem_box.1 (mem_product.1 hz).2)
      refine mem_loopsAt.2 ⟨lift (ZdgChi.mat (p, p, μ)) + π • W, μ, ?_, ?_⟩
      · rw [smul_add, smul_smul, ← pow_succ]
      · rw [map_add, red_smul, add_zero, red_lift]
    have := card_le_card_of_injOn _ mem fun a ha b hb k => by
      obtain ⟨k1, k2⟩ := lift_inj h (a := s) (by omega) (mem_box.1 (mem_product.1 ha).2)
        (mem_box.1 (mem_product.1 hb).2) k
      have := ZdgChi.mat_injective k1
      exact Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).2 k2
    rwa [card_product, card_univ, card_unitsRes h, card_box h (by omega),
      show 2 * s + 1 - (s + 1) = s by omega] at this
  have disj : ∀ p, Disjoint U (loopsAt π s p) := by
    intro p
    refine disjoint_left.2 fun x hx hl => ?_
    obtain ⟨Y, μ, rfl, k⟩ := Lr p x hl
    exact not_dv_succ h (a := s) (by omega) (k ▸ ZdgChi.mat_ne _) (Ud _ hx)
  set Cl := fun p => U ∪ loopsAt π s p
  have Lh : ∀ p, ∀ x ∈ Cl p, Dv π s x := by
    intro p x hx
    rcases mem_union.1 hx with hx | hx
    · exact fun i j => (pow_dvd_pow π (Nat.le_succ s)).trans (Ud x hx i j)
    · obtain ⟨Y, μ, rfl, -⟩ := Lr p x hx
      exact dv_smul _ _
  have clique : ∀ p, ∀ x ∈ Cl p, ∀ y ∈ Cl p, x * y = 0 := by
    intro p x hx y hy
    rcases mem_union.1 hx with ux | lx
    · exact mul_high h (Ud x ux) (Lh p y hy) (by omega)
    rcases mem_union.1 hy with uy | ly
    · exact mul_high h (Lh p x hx) (Ud y uy) (by omega)
    obtain ⟨X, μ, rfl, k⟩ := Lr p x lx
    obtain ⟨Y, ν, rfl, l⟩ := Lr p y ly
    rw [mul_level h, k, l, ZdgChi.mat_mul]
  have adj : ∀ p a b, a = p ∨ b = p → ∀ z ∈ Cl p, e a b * z = 0 ∨ z * e a b = 0 := by
    intro p a b hp z hz
    rcases mem_union.1 hz with uz | lz
    · exact .inr (mul_high h (Ud z uz) (dv_smul s _) (by omega))
    obtain ⟨X, μ, rfl, l⟩ := Lr p z lz
    simp only [he]
    rcases hp with rfl | rfl
    · left
      rw [mul_level h, red_lift, l, ZdgChi.mat_mul]
    · right
      rw [mul_level h, red_lift, l, ZdgChi.mat_mul]
  set A := fun p => (univ.erase p).image fun b => c (e p b)
  set B := fun p => (univ.erase p).image fun a => c (e a p)
  have AB : ∀ p, Disjoint (A p) (B p) := by
    intro p
    refine disjoint_left.2 fun k ka kb => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ka
    obtain ⟨a, ha, m⟩ := mem_image.1 kb
    have pb : p ≠ b := (ne_of_mem_erase hb).symm
    have ap : a ≠ p := ne_of_mem_erase ha
    have z : e p b * e a p = 0 := (ec _ _ _ _).2 rfl
    have ne : e p b ≠ e a p := fun k => esq p b pb (by
      calc e p b * e p b = e p b * e a p := by rw [← k]
        _ = 0 := z)
    exact proper _ _ (e0 p b pb) (e0 a p ap) ne z m.symm
  have cross : ∀ p p', p ≠ p' → (A p ∩ B p').Nonempty := by
    intro p p' ne
    exact ⟨c (e p p'), mem_inter.2 ⟨mem_image_of_mem _ (mem_erase.2 ⟨ne.symm, mem_univ _⟩),
      mem_image_of_mem (fun a => c (e a p')) (mem_erase.2 ⟨ne, mem_univ _⟩)⟩⟩
  have big : ∃ p, ZdgEven.sp (q + 1) ≤ (A p).card + (B p).card := by
    by_contra no
    push Not at no
    have bol := ZdgChi.bollobas univ A B univ (fun _ _ => subset_univ _) (fun _ _ => subset_univ _)
      (fun p _ => AB p) (fun p _ p' _ ne => cross p p' ne)
    set x := ZdgEven.sp (q + 1) - 1 with hx
    have term : ∀ p ∈ (univ : Finset (ZdgChi.Pt (Res π))), (1 : ℚ) / x.choose (x / 2)
        ≤ 1 / (((A p).card + (B p).card).choose (A p).card : ℚ) := by
      intro p _
      have pos : 0 < ((A p).card + (B p).card).choose (A p).card :=
        Nat.choose_pos (Nat.le_add_right _ _)
      have le : ((A p).card + (B p).card).choose (A p).card ≤ x.choose (x / 2) :=
        (Nat.choose_le_choose _ (by have := no p; omega)).trans (Nat.choose_le_middle _ _)
      exact one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)
    have tot := (sum_le_sum term).trans bol
    rw [sum_const, card_univ, cP, nsmul_eq_mul, mul_one_div] at tot
    have cpos : 0 < x.choose (x / 2) := Nat.choose_pos (Nat.div_le_self _ _)
    rw [div_le_one (by exact_mod_cast cpos)] at tot
    have : ZdgEven.sp (q + 1) ≤ x := ZdgEven.sp_le_of (by exact_mod_cast tot)
    have := three_le_sp (n := q + 1) (by omega)
    omega
  obtain ⟨p, hp⟩ := big
  set E := (univ.erase p).image (e p) ∪ (univ.erase p).image (fun a => e a p)
  refine ⟨Cl p, E, ?_, mem_union_left _ (mem_box.2 fun i j => by simp), clique p,
    fun x hx => ?_, ?_⟩
  · rw [card_union_of_disjoint (disj p), cU, cL, mm_odd, pow_succ,
      show q ^ (4 * s) * q = (1 + (q - 1)) * q ^ (4 * s) by
        rw [show 1 + (q - 1) = q by omega, mul_comm], add_mul, one_mul]
  · rcases mem_union.1 hx with hx | hx
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      exact ⟨esq p b (ne_of_mem_erase hb).symm, adj p p b (.inl rfl)⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      exact ⟨esq a p (ne_of_mem_erase ha), adj p a p (.inr rfl)⟩
  · have : E.image c = A p ∪ B p := by
      simp only [E, A, B, image_union, image_image]
      rfl
    rw [σ, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one s)), this,
      card_union_of_disjoint (AB p)]
    exact hp

end Local

theorem two_le_mm {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] {π : R} {t q : ℕ}
    (h : Chain π t q) : 2 ≤ mm 2 q t := by
  have hq := h.two_le
  have ht := h.one_le
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · rw [mm_even]
    exact hq.trans (Nat.le_self_pow (by omega) q)
  · rw [mm_odd]
    exact hq.trans (Nat.le_self_pow (by omega) q)

/-! ### Principal ideal rings -/

/-- The chromatic and clique numbers of `Γ(M₂(R))` for a finite product of chain rings. -/
theorem chromaticNumber_pir {R : Type*} [CommRing R] {ι : Type} [Fintype ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (f : R ≃+* ∀ i, S i)
    (π : ∀ i, S i) (t q : ι → ℕ) (h : ∀ i, Chain (π i) (t i) (q i)) :
    (zdg (M₂ R)).chromaticNumber
        = (∏ i, mm 2 (q i) (t i) + ∑ i, σ (t i) (q i) - 1 : ℕ) ∧
      (zdg (M₂ R)).cliqueNum = ∏ i, mm 2 (q i) (t i) + ∑ i, ee 2 (t i) - 1 := by
  refine ⟨?_, cliqueNum_matrix_pir S f π t q h le_rfl (by omega) (.inl rfl)⟩
  set e := f.mapMatrix.trans (matPi 2 S) with he
  have adjne : ∀ x : {x : M₂ R // ZdgPIR.IsVertex x}, x.1 ≠ 0 := fun x => x.2.1
  choose col proper extra using fun i => local_colouring (h i)
  refine le_antisymm ?_ (le_iInf₂ fun K hK => ?_)
  · let Extra : M₂ R → Type := fun x =>
      {z : Σ i, Fin (σ (t i) (q i)) // col z.1 (e x z.1) = .inr z.2}
    have base : ∀ x, ¬Nonempty (Extra x) → ∀ i, (col i (e x i)).isLeft := by
      intro x n i
      rcases hc : col i (e x i) with a | a
      · rfl
      · exact absurd ⟨⟨⟨i, a⟩, hc⟩⟩ n
    let c : M₂ R → (∀ i, Fin (mm 2 (q i) (t i))) ⊕ (Σ i, Fin (σ (t i) (q i))) := fun x =>
      if H : Nonempty (Extra x) then .inr (Classical.choice H).1
      else .inl fun i => (col i (e x i)).getLeft (base x H i)
    have cp : ∀ x y : M₂ R, x ≠ y → x * y = 0 ∨ y * x = 0 → c x ≠ c y := by
      intro x y ne adj k
      have comp : ∀ i, e x i * e y i = 0 ∨ e y i * e x i = 0 := fun i => by
        rcases adj with z | z
        · left
          have := congrArg (fun m => e m i) z
          simpa using this
        · right
          have := congrArg (fun m => e m i) z
          simpa using this
      have diff : ∀ i, e x i ≠ e y i → col i (e x i) ≠ col i (e y i) := fun i n => by
        rcases comp i with z | z
        · exact proper i _ _ n z
        · exact (proper i _ _ n.symm z).symm
      by_cases Hx : Nonempty (Extra x) <;> by_cases Hy : Nonempty (Extra y)
      · simp only [c, dif_pos Hx, dif_pos Hy] at k
        have k := Sum.inr.inj k
        have a := (Classical.choice Hx).2
        have b := (Classical.choice Hy).2
        rw [← k] at b
        by_cases n : e x (Classical.choice Hx).1.1 = e y (Classical.choice Hx).1.1
        · refine extra _ _ _ a ?_
          have z := comp (Classical.choice Hx).1.1
          rw [← n] at z
          exact z.elim id id
        · exact diff _ n (a.trans b.symm)
      · simp only [c, dif_pos Hx, dif_neg Hy] at k
        exact Sum.inr_ne_inl k
      · simp only [c, dif_neg Hx, dif_pos Hy] at k
        exact Sum.inl_ne_inr k
      · simp only [c, dif_neg Hx, dif_neg Hy] at k
        have k := Sum.inl.inj k
        have ne' : e x ≠ e y := fun k => ne (e.injective k)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ne'
        refine diff i hi ?_
        have a := Sum.inl_getLeft _ (base x Hx i)
        have b := Sum.inl_getLeft _ (base y Hy i)
        rw [← a, ← b]
        exact congrArg _ (congrFun k i)
    have nz : ∀ x : {x : M₂ R // ZdgPIR.IsVertex x}, c x.1 ≠ c 0 :=
      fun x => cp x.1 0 (adjne x) (.inl (mul_zero _))
    let C : (zdg (M₂ R)).Coloring {w // w ≠ c 0} :=
      SimpleGraph.Coloring.mk (fun x => ⟨_, nz x⟩) fun {x y} adj k =>
        cp x.1 y.1 (fun k' => adj.1 (Subtype.ext k')) adj.2 (congrArg Subtype.val k)
    have := C.colorable
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_sum, Fintype.card_pi,
      Fintype.card_sigma] at this
    simp only [Fintype.card_fin] at this
    exact this.chromaticNumber_le
  · obtain ⟨C⟩ := hK
    suffices ∏ i, mm 2 (q i) (t i) + ∑ i, σ (t i) (q i) - 1 ≤ K by exact_mod_cast this
    set one : ∀ i, M₂ (S i) → M₂ R := fun i x => e.symm (Pi.single i x) with hone
    have ev : ∀ i x, e (one i x) = Pi.single i x := fun i x => e.apply_symm_apply _
    have one0 : ∀ i x, x ≠ 0 → one i x ≠ 0 := fun i x nx k => by
      have := congrArg (fun m => e m i) k
      simp only [ev, Pi.single_eq_same, map_zero, Pi.zero_apply] at this
      exact nx this
    have zero_of : ∀ a b : M₂ R, (∀ j, e a j * e b j = 0) → a * b = 0 := fun a b z => by
      refine e.injective ?_
      rw [map_mul, map_zero]
      exact funext z
    set c : M₂ R → Option (Fin K) := fun x =>
      if hx : ZdgPIR.IsVertex x then some (C ⟨x, hx⟩) else none with hc
    have cne : ∀ x y : M₂ R, ZdgPIR.IsVertex x → ZdgPIR.IsVertex y → x ≠ y →
        x * y = 0 ∨ y * x = 0 → c x ≠ c y := by
      intro x y hx hy ne adj k
      simp only [hc, dif_pos hx, dif_pos hy, Option.some.injEq] at k
      exact C.valid (show (zdg (M₂ R)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from
        ⟨fun k => ne (congrArg Subtype.val k), adj⟩) k
    have csome : ∀ x, ZdgPIR.IsVertex x → c x ∈ univ.image (some : Fin K → Option (Fin K)) :=
      fun x hx => by
        simp only [hc, dif_pos hx]
        exact mem_image_of_mem _ (mem_univ _)
    have vert : ∀ x y : M₂ R, x ≠ 0 → y ≠ 0 → x * y = 0 ∨ y * x = 0 → ZdgPIR.IsVertex x :=
      fun x y x0 y0 z => ⟨x0, y, y0, z⟩
    have two : ∀ i, 2 ≤ mm 2 (q i) (t i) := fun i => two_le_mm (h i)
    have loc : ∀ i, ∃ Z E : Finset (M₂ (S i)), Z.card = mm 2 (q i) (t i) ∧ (0 : M₂ (S i)) ∈ Z ∧
        (∀ x ∈ Z, ∀ y ∈ Z, x * y = 0) ∧ (∀ x ∈ E, x * x ≠ 0 ∧ ∀ z ∈ Z, x * z = 0 ∨ z * x = 0) ∧
        σ (t i) (q i) ≤ (E.image fun x => c (one i x)).card := by
      intro i
      refine local_lower (h i) (fun x => c (one i x)) fun x y x0 y0 ne z => ?_
      have z' : one i x * one i y = 0 := zero_of _ _ fun j => by
        rw [ev, ev, ← Pi.mul_apply, ← Pi.single_mul, z, Pi.single_zero, Pi.zero_apply]
      refine cne _ _ (vert _ _ (one0 i x x0) (one0 i y y0) (.inl z'))
        (vert _ _ (one0 i y y0) (one0 i x x0) (.inr z')) (fun k => ne ?_) (.inl z')
      have := congrArg (fun m => e m i) k
      simpa only [ev, Pi.single_eq_same] using this
    choose Z E cZ zZ mZ mE big using loc
    set Q := ((Fintype.piFinset Z).image e.symm).erase 0 with hQ
    have memQ : ∀ y ∈ Q, y ≠ 0 ∧ ∀ i, e y i ∈ Z i := by
      intro y hy
      obtain ⟨n0, hy⟩ := mem_erase.1 hy
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hy
      exact ⟨n0, fun i => by rw [e.apply_symm_apply]; exact Fintype.mem_piFinset.1 hg i⟩
    have cQ : Q.card = ∏ i, mm 2 (q i) (t i) - 1 := by
      rw [hQ, card_erase_of_mem, card_image_of_injective _ e.symm.injective,
        Fintype.card_piFinset]
      · simp only [cZ]
      · exact mem_image.2 ⟨0, Fintype.mem_piFinset.2 zZ, map_zero _⟩
    have QQ : ∀ x ∈ Q, ∀ y ∈ Q, x * y = 0 := fun x hx y hy =>
      zero_of _ _ fun j => mZ j _ ((memQ x hx).2 j) _ ((memQ y hy).2 j)
    have Qv : ∀ y ∈ Q, ZdgPIR.IsVertex y := fun y hy =>
      vert _ _ (memQ y hy).1 (memQ y hy).1 (.inl (QQ y hy y hy))
    have E0 : ∀ i, ∀ z ∈ E i, z ≠ 0 := fun i z hz k => (mE i z hz).1 (by rw [k, mul_zero])
    have Ev : ∀ i, ∀ z ∈ E i, ZdgPIR.IsVertex (one i z) := by
      intro i z hz
      obtain ⟨w, hw, w0⟩ := exists_mem_ne (show 1 < (Z i).card by rw [cZ]; exact two i) 0
      rcases (mE i z hz).2 w hw with k | k
      · refine vert _ _ (one0 i z (E0 i z hz)) (one0 i w w0) (.inl (zero_of _ _ fun j => ?_))
        rw [ev, ev, ← Pi.mul_apply, ← Pi.single_mul, k, Pi.single_zero, Pi.zero_apply]
      · refine vert _ _ (one0 i z (E0 i z hz)) (one0 i w w0) (.inr (zero_of _ _ fun j => ?_))
        rw [ev, ev, ← Pi.mul_apply, ← Pi.single_mul, k, Pi.single_zero, Pi.zero_apply]
    set D := Q.image c with hD
    set F := fun i => (E i).image fun x => c (one i x) with hF
    have cD : D.card = Q.card := card_image_of_injOn fun x hx y hy k => by
      by_contra ne
      exact cne x y (Qv x hx) (Qv y hy) ne (.inl (QQ x hx y hy)) k
    have DF : ∀ i, Disjoint D (F i) := by
      intro i
      refine disjoint_left.2 fun k kd kf => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 kd
      obtain ⟨z, hz, m⟩ := mem_image.1 kf
      have ne : one i z ≠ y := fun k => by
        have yy := congrArg (fun m => e m i) (QQ y hy y hy)
        simp only [← k, map_mul, ev, Pi.mul_apply, Pi.single_eq_same, map_zero,
          Pi.zero_apply] at yy
        exact (mE i z hz).1 yy
      refine cne _ _ (Ev i z hz) (Qv y hy) ne ?_ m
      rcases (mE i z hz).2 _ ((memQ y hy).2 i) with k | k
      · refine .inl (zero_of _ _ fun j => ?_)
        rw [ev]
        by_cases ij : j = i
        · subst ij
          rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne ij, zero_mul]
      · refine .inr (zero_of _ _ fun j => ?_)
        rw [ev]
        by_cases ij : j = i
        · subst ij
          rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne ij, mul_zero]
    have off : ∀ (a b : ι) (x : M₂ (S a)), b ≠ a → (Pi.single a x : ∀ l, M₂ (S l)) b = 0 :=
      fun a b x n => Pi.single_eq_of_ne (M := fun l => M₂ (S l)) n x
    have FF : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint F := by
      intro i _ j _ ij
      refine disjoint_left.2 fun k ki kj => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.1 ki
      obtain ⟨w, hw, m⟩ := mem_image.1 kj
      have z0 : one i z * one j w = 0 := zero_of _ _ fun l => by
        rw [ev, ev]
        by_cases li : l = i
        · subst li
          rw [off j l w ij, mul_zero]
        · rw [off i l z li, zero_mul]
      have ne : one i z ≠ one j w := fun k => by
        have := congrArg (fun m => e m i) k
        simp only [ev, Pi.single_eq_same, off j i w ij] at this
        exact E0 i z hz this
      exact cne _ _ (Ev i z hz) (Ev j w hw) ne (.inl z0) m.symm
    have all : D ∪ univ.biUnion F ⊆ univ.image (some : Fin K → Option (Fin K)) := by
      refine union_subset (fun k hk => ?_) (biUnion_subset.2 fun i _ k hk => ?_)
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
        exact csome y (Qv y hy)
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hk
        exact csome _ (Ev i z hz)
    have tot := card_le_card all
    rw [card_union_of_disjoint ((disjoint_biUnion_right _ _ _).2 fun i _ => DF i),
      card_biUnion FF, card_image_of_injective _ (Option.some_injective _), card_univ,
      Fintype.card_fin, cD, cQ] at tot
    have le := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => big i
    have pos : 0 < ∏ i, mm 2 (q i) (t i) := prod_pos fun i _ => by
      have := two i
      omega
    change ∑ i, σ (t i) (q i) ≤ ∑ i, (F i).card at le
    omega

/-- `Γ(M₂(R))` is weakly perfect exactly when every local factor has even nilpotency index. -/
theorem weaklyPerfect_iff {R : Type*} [CommRing R] {ι : Type} [Fintype ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (f : R ≃+* ∀ i, S i)
    (π : ∀ i, S i) (t q : ι → ℕ) (h : ∀ i, Chain (π i) (t i) (q i)) :
    (zdg (M₂ R)).chromaticNumber = (zdg (M₂ R)).cliqueNum ↔ ∀ i, Even (t i) := by
  obtain ⟨chi, om⟩ := chromaticNumber_pir S f π t q h
  have le : ∀ i, ee 2 (t i) ≤ σ (t i) (q i) ∧ (¬Even (t i) → ee 2 (t i) < σ (t i) (q i)) := by
    intro i
    have := (h i).two_le
    have := three_le_sp (n := q i + 1) (by omega)
    unfold ee σ
    split_ifs with he
    · exact ⟨le_rfl, fun n => absurd he n⟩
    · omega
  have pos : 0 < ∏ i, mm 2 (q i) (t i) := prod_pos fun i _ => by
    have := two_le_mm (h i)
    omega
  have sumle := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => (le i).1
  rw [chi, om, Nat.cast_inj]
  constructor
  · intro k i
    by_contra n
    have := sum_lt_sum (fun i (_ : i ∈ (univ : Finset ι)) => (le i).1)
      ⟨i, mem_univ i, (le i).2 n⟩
    omega
  · intro ev
    have e : ∑ i, σ (t i) (q i) = ∑ i, ee 2 (t i) := sum_congr rfl fun i _ => by
      rw [σ, ee, if_pos (ev i), if_pos (ev i)]
    rw [e]

/-- `Γ(M₂(ℤ/mℤ))` for every `m ≠ 0`: `χ = m² / s - 1 + ∑_{p ∣ s} sp (p + 1)`, where `s` is the
product of the primes dividing `m` with odd exponent. -/
theorem chromaticNumber_zmod (m : ℕ) (hm : m ≠ 0) :
    (zdg (M₂ (ZMod m))).chromaticNumber
      = (m ^ 2 / (∏ p ∈ m.primeFactors.filter fun p => ¬Even (m.factorization p), p)
        + (∑ p ∈ m.primeFactors.filter fun p => ¬Even (m.factorization p), ZdgEven.sp (p + 1))
        - 1 : ℕ) := by
  have pr : ∀ p : m.primeFactors, Fact (p : ℕ).Prime := fun p =>
    ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have pos : ∀ p : m.primeFactors, 1 ≤ m.factorization p := fun p =>
    (Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd hm
      (Nat.dvd_of_mem_primeFactors p.2)
  have : ∀ p : m.primeFactors, NeZero ((p : ℕ) ^ m.factorization p) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [(chromaticNumber_pir (R := ZMod m)
    (fun p : m.primeFactors => ZMod ((p : ℕ) ^ m.factorization p))
    (ZMod.equivPi m hm) (fun p => ((p : ℕ) : ZMod ((p : ℕ) ^ m.factorization p)))
    (fun p => m.factorization p) (fun p => p) (fun p => chain_zmod _ _ (pos p))).1,
    prod_coe_sort m.primeFactors fun p => mm 2 p (m.factorization p),
    sum_coe_sort m.primeFactors fun p => σ (m.factorization p) p]
  set s := ∏ p ∈ m.primeFactors.filter fun p => ¬Even (m.factorization p), p with hs
  have s0 : 0 < s := prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos
  have e : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have := Nat.prod_factorization_pow_eq_self hm
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have key : (∏ p ∈ m.primeFactors, mm 2 p (m.factorization p)) * s = m ^ 2 := by
    rw [show m ^ 2 = ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 by rw [prod_pow, e], hs,
      prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rcases Nat.even_or_odd' (m.factorization p) with ⟨k, hk | hk⟩
    · rw [hk, mm_even, if_neg (not_not.2 (even_two_mul k)), mul_one, ← pow_mul]
      congr 1
      omega
    · rw [hk, mm_odd, if_pos (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)), ← pow_succ,
        ← pow_mul]
      congr 1
      omega
  have sums : ∑ p ∈ m.primeFactors, σ (m.factorization p) p
      = ∑ p ∈ m.primeFactors.filter fun p => ¬Even (m.factorization p), ZdgEven.sp (p + 1) := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold σ
    split_ifs <;> rfl
  rw [sums, ← key, Nat.mul_div_cancel _ s0]

end ZdgProd
