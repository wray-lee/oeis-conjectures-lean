import Proofs.StackBBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Even fibers of the type-B stack-sorting map

Defant, *Stack-sorting for Coxeter groups*, arXiv:2104.03215, Conjectures 9.1 and 9.2:
for odd `n` every element of `B_n` has an even number of preimages under `s_B`; in particular
no element has exactly one preimage.
-/

namespace StackB

open T

/-! ### Every signed word has unique block data -/

lemma exists_blocks : ∀ (k : ℕ) (L : List ℤ), L.length ≤ k → L.Nodup → 0 ∉ L →
    ∃ D : List Blk, els D = L ∧ (∀ b ∈ D, Good b) ∧ D.Pairwise fun p q => p.1 < q.1 := by
  intro k
  induction k with
  | zero =>
    intro L hL _ _
    exact ⟨[], by simp at hL; simp [els, hL], by simp, List.Pairwise.nil⟩
  | succ k ih =>
    intro L hL hd h0
    by_cases hne : L = []
    · exact ⟨[], by simp [els, hne], by simp, List.Pairwise.nil⟩
    obtain ⟨A, a, B, rfl, hA, hB⟩ := exists_split hne hd
    simp only [List.length_append, List.length_cons] at hL
    simp only [List.mem_append, List.mem_cons, not_or] at h0
    have hd1 := List.nodup_append.mp hd
    obtain ⟨t, ht, ht'⟩ := exists_heap A.length A le_rfl hd1.1
    obtain ⟨D, hD, hg, hp⟩ := ih B (by omega) (List.nodup_cons.mp hd1.2.1).2 h0.2.2
    refine ⟨(a, t) :: D, by rw [els_cons, hD, ht'], ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨fun h => h0.2.1 h.symm, ht, by simpa [ht'] using hA⟩
      · exact hg b hb
    · rw [List.pairwise_cons]
      refine ⟨fun b hb => hB b.1 ?_, hp⟩
      rw [← hD]
      exact List.mem_flatMap.mpr ⟨b, hb, by simp [blk]⟩

lemma lt_els {c : ℤ} {D : List Blk} (hg : ∀ b ∈ D, Good b) (h : ∀ b ∈ D, c < b.1) :
    ∀ x ∈ els D, c < x := by
  intro x hx
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
  exact lt_of_lt_of_le (h b hb) (le_of_mem_blk (hg b hb) hx)

lemma els_inj : ∀ {D D' : List Blk}, (∀ b ∈ D, Good b) → (∀ b ∈ D', Good b) →
    (D.Pairwise fun p q => p.1 < q.1) → (D'.Pairwise fun p q => p.1 < q.1) →
    els D = els D' → D = D'
  | [], [], _, _, _, _, _ => rfl
  | [], b :: D', _, _, _, _, h => by rw [els_cons] at h; simp [els] at h
  | b :: D, [], _, _, _, _, h => by rw [els_cons] at h; simp [els] at h
  | (c, t) :: D, (c', t') :: D', h1, h2, h3, h4, h => by
    rw [List.pairwise_cons] at h3 h4
    have g1 := h1 _ List.mem_cons_self
    have g2 := h2 _ List.mem_cons_self
    have k1 : ∀ b ∈ D, Good b := fun b hb => h1 b (List.mem_cons_of_mem _ hb)
    have k2 : ∀ b ∈ D', Good b := fun b hb => h2 b (List.mem_cons_of_mem _ hb)
    rw [els_cons, els_cons] at h
    obtain ⟨e1, e2, e3⟩ := split_unique h g1.2.2 (lt_els k1 h3.1) g2.2.2 (lt_els k2 h4.1)
    simp only at e2
    have e4 : t = t' := ino_inj g1.2.1 g2.2.1 e1
    rw [e4, e2, els_inj k1 k2 h3.2 h4.2 e3]

lemma word_inj {n : ℕ} {S S' : List Blk} (h : Valid n S) (h' : Valid n S')
    (hw : word S = word S') : S = S' := by
  have e : srt S = srt S' := els_inj
    (fun b hb => h.good b ((srt_perm S).mem_iff.mp hb))
    (fun b hb => h'.good b ((srt_perm S').mem_iff.mp hb))
    (srt_sorted h.dec) (srt_sorted h'.dec) hw
  have hp : S.Perm S' := (srt_perm S).symm.trans (e ▸ srt_perm S')
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (by omega)) h.dec h'.dec hp

lemma exists_valid {n : ℕ} {L : List ℤ} (hl : L.length = n) (hd : (L.map abs).Nodup)
    (hr : ∀ x ∈ L, 1 ≤ |x| ∧ |x| ≤ n) : ∃ S, Valid n S ∧ word S = L := by
  obtain ⟨D, hD, hg, hp⟩ := exists_blocks L.length L le_rfl (List.Nodup.of_map _ hd)
    (fun h => by have := (hr 0 h).1; simp at this)
  let S := D.mergeSort fun p q => decide (|q.1| ≤ |p.1|)
  have hS : S.Perm D := List.mergeSort_perm _ _
  have he : (els S).Perm L := hD ▸ hS.flatMap_right blk
  have hne : D.Pairwise fun p q => |p.1| ≠ |q.1| := by
    rw [← hD, els, List.map_flatMap, List.nodup_flatMap] at hd
    refine hd.2.imp ?_
    intro p q h e
    exact h (a := |p.1|) (by simp [blk]) (by simp [blk, e])
  have hdec : S.Pairwise fun p q => |q.1| < |p.1| := by
    have h1 : S.Pairwise fun p q => |q.1| ≤ |p.1| := by
      have := List.pairwise_mergeSort (le := fun p q : Blk => decide (|q.1| ≤ |p.1|))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) D
      exact this.imp (fun h => by simpa using h)
    have h2 := (hS.pairwise_iff (R := fun p q : Blk => |p.1| ≠ |q.1|)
      (fun {x y} h => Ne.symm h)).mpr hne
    exact (h1.and h2).imp (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))
  have hv : Valid n S := ⟨hdec, fun b hb => hg b (hS.mem_iff.mp hb), by rw [he.length_eq, hl],
    (he.map abs).nodup_iff.mpr hd, fun x hx => hr x (he.mem_iff.mp hx)⟩
  refine ⟨S, hv, ?_⟩
  have : srt S = D := List.Perm.eq_of_pairwise
    (fun a b _ _ h1 h2 => absurd h1 (by omega)) (srt_sorted hdec) hp ((srt_perm S).trans hS)
  rw [word, this, hD]

/-! ### The involution on block data -/

def tot : List Blk → ℕ
  | [] => 0
  | b :: S => size b.2 + 1 + tot S

lemma tot_eq : ∀ S : List Blk, tot S = (els S).length
  | [] => rfl
  | b :: S => by rw [els_cons]; simp [tot, tot_eq S, length_ino]; omega

/-- Act on the first block whose tail has even total size: change the sign of its minimum if
    the block is a single entry, and otherwise swap two children in its tree. -/
def inv : List Blk → List Blk
  | [] => []
  | b :: S =>
    if Odd (tot S) then b :: inv S
    else if b.2 = nil then (-b.1, nil) :: S
    else (b.1, hop b.2) :: S

lemma inv_abs : ∀ S : List Blk, (inv S).map (fun b => |b.1|) = S.map fun b => |b.1|
  | [] => rfl
  | b :: S => by
    unfold inv
    split_ifs
    · simp [inv_abs S]
    · simp
    · simp

lemma inv_els : ∀ S : List Blk, ((els (inv S)).map abs).Perm ((els S).map abs)
  | [] => List.Perm.refl _
  | b :: S => by
    unfold inv
    split_ifs with h1 h2
    · rw [els_cons, els_cons]
      simp only [List.map_append, List.map_cons]
      exact ((inv_els S).cons _).append_left _
    · rw [els_cons, els_cons, h2]
      simp [ino]
    · rw [els_cons, els_cons]
      simp only [List.map_append, List.map_cons]
      exact ((hop_perm b.2).map abs).append_right _

lemma tot_inv (S : List Blk) : tot (inv S) = tot S := by
  have := (inv_els S).length_eq
  simp only [List.length_map] at this
  rw [tot_eq, tot_eq, this]

/-- In the last case the tree has positive even size. -/
lemma even_size {b : Blk} {S : List Blk} (h : Odd (tot (b :: S))) (h1 : ¬ Odd (tot S)) :
    Even (size b.2) := by
  simp only [tot] at h
  rw [Nat.odd_iff] at h h1
  rw [Nat.even_iff]; omega

lemma inv_good : ∀ {S : List Blk}, (∀ b ∈ S, Good b) → ∀ b ∈ inv S, Good b
  | [], _, b, hb => by simp [inv] at hb
  | a :: S, h, b, hb => by
    have ha := h a List.mem_cons_self
    have hS : ∀ b ∈ S, Good b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    unfold inv at hb
    split_ifs at hb with h1 h2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact inv_good hS b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨neg_ne_zero.mpr ha.1, trivial, by simp [ino]⟩
      · exact hS b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨ha.1, heap_hop ha.2.1, fun x hx => ha.2.2 x ((hop_perm a.2).mem_iff.mp hx)⟩
      · exact hS b hb

lemma inv_out : ∀ {S : List Blk}, (∀ b ∈ S, Good b) → Odd (tot S) → out (inv S) = out S
  | [], _, _ => rfl
  | a :: S, h, ho => by
    unfold inv
    split_ifs with h1 h2
    · rw [out_cons, out_cons, inv_out (fun b hb => h b (List.mem_cons_of_mem _ hb)) h1]
    · have ha := (h a List.mem_cons_self).1
      rw [out_cons, out_cons]
      congr 1
      unfold chunk mir
      simp only [h2, pre]
      rcases lt_or_gt_of_ne ha with h3 | h3
      · rw [if_neg (by omega), if_pos h3]; simp
      · rw [if_pos (by omega), if_neg (by omega)]; simp
    · rw [out_cons, out_cons]
      congr 1
      unfold chunk
      simp only [pre_hop (even_size ho h1)]

lemma inv_inv : ∀ {S : List Blk}, Odd (tot S) → inv (inv S) = S
  | [], _ => rfl
  | a :: S, ho => by
    by_cases h1 : Odd (tot S)
    · have e : inv (a :: S) = a :: inv S := by rw [inv, if_pos h1]
      rw [e, inv, if_pos (by rwa [tot_inv]), inv_inv h1]
    · by_cases h2 : a.2 = nil
      · have e : inv (a :: S) = (-a.1, nil) :: S := by rw [inv, if_neg h1, if_pos h2]
        rw [e, inv, if_neg h1, if_pos rfl]
        simp only [neg_neg]
        rw [← h2]
      · have e : inv (a :: S) = (a.1, hop a.2) :: S := by rw [inv, if_neg h1, if_neg h2]
        rw [e, inv, if_neg h1, if_neg (hop_ne_nil h2)]
        simp only [hop_hop (even_size ho h1)]

lemma inv_ne : ∀ {S : List Blk}, (∀ b ∈ S, Good b) → Odd (tot S) → inv S ≠ S
  | [], _, h => by simp [tot] at h
  | a :: S, h, ho => by
    unfold inv
    split_ifs with h1 h2
    · intro e
      exact inv_ne (fun b hb => h b (List.mem_cons_of_mem _ hb)) h1 (List.cons.inj e).2
    · intro e
      have h3 := congrArg Prod.fst (List.cons.inj e).1
      have h4 := (h a List.mem_cons_self).1
      simp only at h3; omega
    · intro e
      exact hop_ne (even_size ho h1) h2 (congrArg Prod.snd (List.cons.inj e).1)

lemma inv_valid {n : ℕ} {S : List Blk} (h : Valid n S) : Valid n (inv S) := by
  have hp := inv_els S
  refine ⟨?_, inv_good h.good, ?_, hp.nodup_iff.mpr h.nodup, ?_⟩
  · have h1 : (S.map fun b => |b.1|).Pairwise fun x y => y < x := List.pairwise_map.mpr h.dec
    rw [← inv_abs] at h1
    exact List.pairwise_map.mp h1
  · have := hp.length_eq
    simp only [List.length_map] at this
    rw [this, h.len]
  · intro x hx
    have h1 : |x| ∈ (els S).map abs := hp.mem_iff.mp (List.mem_map_of_mem hx)
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h1
    rw [← hxy]; exact h.rng y hy

/-! ### Elements of `B_n` as signed words -/

/-- The signed left half `w(1), …, w(n)` of `w`. -/
def leftHalf (n : ℕ) (w : Equiv.Perm (Fin (2 * n))) (i : Fin n) : ℤ :=
  sig n (w ⟨i.val, by omega⟩)

/-- The signed left half of `s_B(w)`. -/
def sB (n : ℕ) (w : Equiv.Perm (Fin (2 * n))) : Fin n → ℤ := sBf n (leftHalf n w)

/-- The fiber of `s_B` over the element of `B_n` with signed left half `v`. -/
abbrev Fiber (n : ℕ) (v : Fin n → ℤ) : Type :=
  { w : Equiv.Perm (Fin (2 * n)) // IsB n w ∧ sB n w = v }

lemma fullVal_leftHalf {n : ℕ} {w : Equiv.Perm (Fin (2 * n))} (hw : IsB n w) (P : Fin (2 * n)) :
    fullVal n (leftHalf n w) P = sig n (w P) := by
  have hP := P.isLt
  by_cases h : P.val < n
  · rw [fullVal_left (p := ⟨P.val, h⟩) rfl]; rfl
  · have e : P.val = 2 * n - 1 - (2 * n - 1 - P.val) := by omega
    rw [fullVal_right (p := ⟨2 * n - 1 - P.val, by omega⟩) e, leftHalf, ← sig_neg, ← hw]
    congr 2
    exact Fin.ext (by rw [rev_val]; simp only; omega)

lemma leftHalf_inj {n : ℕ} {w w' : Equiv.Perm (Fin (2 * n))} (hw : IsB n w) (hw' : IsB n w')
    (h : leftHalf n w = leftHalf n w') : w = w' := by
  ext P
  have := fullVal_leftHalf hw P
  rw [h, fullVal_leftHalf hw'] at this
  exact congrArg Fin.val (sig_inj n this).symm

lemma leftHalf_rng {n : ℕ} (w : Equiv.Perm (Fin (2 * n))) :
    ∀ x ∈ List.ofFn (leftHalf n w), 1 ≤ |x| ∧ |x| ≤ n := by
  intro x hx
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
  exact ⟨sig_abs_pos n _, sig_abs_le n _⟩

lemma leftHalf_nodup {n : ℕ} {w : Equiv.Perm (Fin (2 * n))} (hw : IsB n w) :
    ((List.ofFn (leftHalf n w)).map abs).Nodup := by
  rw [List.map_ofFn, List.nodup_ofFn]
  intro i j hij
  simp only [Function.comp, leftHalf] at hij
  rcases abs_eq_abs.mp hij with h | h
  · have := w.injective (sig_inj n h)
    exact Fin.ext (by simpa using this)
  · rw [← sig_neg, ← hw] at h
    have := congrArg Fin.val (w.injective (sig_inj n h))
    rw [rev_val] at this
    simp only at this
    omega

lemma exists_sig {n : ℕ} {y : ℤ} (h1 : 1 ≤ |y|) (h2 : |y| ≤ n) : ∃ x, sig n x = y := by
  rcases lt_or_ge y 0 with h | h
  · rw [abs_of_neg h] at h1 h2
    refine ⟨⟨(y + n).toNat, by omega⟩, ?_⟩
    unfold sig
    simp only
    rw [if_pos (by omega)]; omega
  · rw [abs_of_nonneg h] at h1 h2
    refine ⟨⟨(y + n - 1).toNat, by omega⟩, ?_⟩
    unfold sig
    simp only
    rw [if_neg (by omega)]; omega

lemma exists_perm {n : ℕ} {S : List Blk} (hv : Valid n S) :
    ∃ w, IsB n w ∧ List.ofFn (leftHalf n w) = word S := by
  have hlen : (word S).length = n := by rw [(word_perm S).length_eq, hv.len]
  obtain ⟨f, hf⟩ : ∃ f : Fin n → ℤ, List.ofFn f = word S := by
    refine ⟨fun i => (word S)[i.val]'(by omega), ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2; simp
  have hinj := good_inj hv hf.symm
  have hr : ∀ i, 1 ≤ |f i| ∧ |f i| ≤ n := fun i =>
    hv.rng _ ((word_perm S).mem_iff.mp (by rw [← hf]; simp))
  have hex : ∀ P, ∃ x, sig n x = fullVal n f P := by
    intro P
    have hP := P.isLt
    by_cases h : P.val < n
    · rw [fullVal_left (p := ⟨P.val, h⟩) rfl]
      exact exists_sig (hr _).1 (hr _).2
    · have e : P.val = 2 * n - 1 - (2 * n - 1 - P.val) := by omega
      rw [fullVal_right (p := ⟨2 * n - 1 - P.val, by omega⟩) e]
      exact exists_sig (by rw [abs_neg]; exact (hr _).1) (by rw [abs_neg]; exact (hr _).2)
  choose g hg using hex
  have hgi : Function.Injective g := by
    intro P Q h
    apply hinj
    rw [← hg, ← hg, h]
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi), ?_, ?_⟩
  · intro P
    apply sig_inj n
    rw [sig_neg]
    simp only [Equiv.ofBijective_apply, hg, fullVal_rev]
  · rw [← hf]
    congr 1
    funext i
    simp only [leftHalf, Equiv.ofBijective_apply, hg]
    exact fullVal_left rfl

/-! ### Conjectures 9.1 and 9.2 -/

/-- Block data with a prescribed image. -/
abbrev Dat (n : ℕ) (v : Fin n → ℤ) : Type := { S : List Blk // Valid n S ∧ out S = List.ofFn v }

lemma exists_equiv (n : ℕ) (v : Fin n → ℤ) : Nonempty (Fiber n v ≃ Dat n v) := by
  have h : ∀ w : Fiber n v, ∃ S : Dat n v, word S.1 = List.ofFn (leftHalf n w.1) := by
    rintro ⟨w, hw, hwv⟩
    obtain ⟨S, hS, hS'⟩ := exists_valid (by simp) (leftHalf_nodup hw) (leftHalf_rng w)
    exact ⟨⟨S, hS, by rw [← sBf_eq_out hS hS', ← hwv]; rfl⟩, hS'⟩
  choose F hF using h
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro w w' e
    have h1 := hF w
    rw [e, hF w'] at h1
    exact Subtype.ext (leftHalf_inj w.2.1 w'.2.1 (List.ofFn_injective h1).symm)
  · rintro ⟨S, hS, hSv⟩
    obtain ⟨w, hw, hw'⟩ := exists_perm hS
    have h2 : sB n w = v := by
      apply List.ofFn_injective
      rw [← hSv, ← sBf_eq_out hS hw'.symm]; rfl
    refine ⟨⟨w, hw, h2⟩, ?_⟩
    apply Subtype.ext
    exact word_inj (F _).2.1 hS (by rw [hF, hw'])

lemma even_card_of_involution {α : Type*} [Fintype α] (g : α → α) (h1 : ∀ a, g (g a) = a)
    (h2 : ∀ a, g a ≠ a) : Even (Fintype.card α) := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have := Finset.sum_ninvolution (s := (Finset.univ : Finset α)) (f := fun _ => (1 : ZMod 2)) g
    (fun _ => by decide) (fun a _ => h2 a) (fun _ => Finset.mem_univ _) h1
  simpa using this

noncomputable instance (n : ℕ) (v : Fin n → ℤ) : Fintype (Fiber n v) := by
  classical
  unfold Fiber
  infer_instance

/-- **Conjecture 9.1** of arXiv:2104.03215: for odd `n`, every fiber of
    `s_B : B_n → B_n` has even cardinality. -/
theorem even_card_fiber (n : ℕ) (hn : Odd n) (v : Fin n → ℤ) :
    Even (Fintype.card (Fiber n v)) := by
  obtain ⟨e⟩ := exists_equiv n v
  have ho : ∀ S : Dat n v, Odd (tot S.1) := fun S => by rw [tot_eq, S.2.1.len]; exact hn
  let g : Dat n v → Dat n v := fun S =>
    ⟨inv S.1, inv_valid S.2.1, by rw [inv_out S.2.1.good (ho S)]; exact S.2.2⟩
  refine even_card_of_involution (fun w => e.symm (g (e w))) ?_ ?_
  · intro w
    have : g (g (e w)) = e w := Subtype.ext (inv_inv (ho (e w)))
    simp [this]
  · intro w h
    have h3 : g (e w) = e w := by
      have := congrArg e h
      simpa using this
    exact inv_ne (e w).2.1.good (ho (e w)) (congrArg Subtype.val h3)

/-- **Conjecture 9.2** of arXiv:2104.03215: for odd `n`, no element has exactly one preimage. -/
theorem card_fiber_ne_one (n : ℕ) (hn : Odd n) (v : Fin n → ℤ) :
    Fintype.card (Fiber n v) ≠ 1 := by
  intro h
  have := even_card_fiber n hn v
  rw [h] at this
  exact absurd this (by decide)

end StackB
