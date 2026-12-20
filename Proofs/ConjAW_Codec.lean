import Proofs.ConjAW_Masks

namespace ConjAW

/-!
Encoding and decoding for general A. The A=5 numerical values in `w5Enc`/`w5Enc_use`/`w5Enc_eq`
(`H=9d+2r`, `B=126`) are replaced by `hgtA`/`nVert`/`letterB`, and the letter existence in
`w5_decode_word` by `lettersW`. The definition of `Enc` is parametrised verbatim from the
source, and its properties are stated as in the source.
-/

open Finset SimpleGraph
open Leaper

variable {A d r : ℕ}

/-- Reading is selection (corresponding to `w5_reads_selected`): the layer bound follows from
`okW`, giving `i≤A+1`; the coarse bound `i<cutWidth A+cutWidth A`, that is, `i≤2A`, is used
instead of the A=5 bound `i<6`. -/
theorem edgeArc_dirW {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {v w s1 s2 : ℕ}
    (h1 : edgeArcW a b v w s1) (h2 : edgeArcW a b v w s2) : s1 = s2 := by
  unfold edgeArcW at h1 h2; omega

theorem edgeArc_targetW {a b : ℕ} (hb : 0 < b) {v w1 w2 s : ℕ}
    (h1 : edgeArcW a b v w1 s) (h2 : edgeArcW a b v w2 s) : w1 = w2 := by
  unfold edgeArcW at h1 h2; omega

private theorem edgeArcW_not_swap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {v w s1 s2 : ℕ}
    (h1 : edgeArcW a b v w s1) (h2 : edgeArcW a b w v s2) : False := by
  unfold edgeArcW at h1 h2; omega

private theorem adj_of_arcW (hA2 : 2 ≤ A) (hd : 0 < d) {v w : Fin (nVert A d r)} {s : ℕ}
    (h : edgeArcW (aA A d r) (bA A d r) v.val w.val s) : (graphW A d r).Adj v w := by
  rw [graphW, piGraph_adj]
  unfold edgeArcW at h
  rcases h with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · refine ⟨?_, Or.inl e⟩
    have ha : 0 < aA A d r := by
      unfold aA
      have := Nat.mul_pos (show 0 < A - 1 by omega) hd
      omega
    intro hEq
    have hv : v.val = w.val := congrArg Fin.val hEq
    omega
  · refine ⟨?_, Or.inr (Or.inr (Or.inr e))⟩
    have hb : 0 < bA A d r := by
      unfold bA
      have := Nat.mul_pos (show 0 < A by omega) hd
      omega
    intro hEq
    have hv : v.val = w.val := congrArg Fin.val hEq
    omega

private theorem mem_edgeFinset_of_arcW (hA2 : 2 ≤ A) (hd : 0 < d) {v w : Fin (nVert A d r)} {s : ℕ}
    (h : edgeArcW (aA A d r) (bA A d r) v.val w.val s) : s(v, w) ∈ (graphW A d r).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact adj_of_arcW hA2 hd h

private theorem okW_layer {p : specAW} {m i s : ℕ} (ok : okW p m) (hb : m.testBit (2*i+s) = true) :
    i < p.1 := by
  by_contra h
  have hge : 2*p.1 ≤ 2*i+s := by omega
  have hlt : m < 2^(2*i+s) := lt_of_lt_of_le ok.1 (Nat.pow_le_pow_right (by decide) hge)
  rw [Nat.testBit_lt_two_pow hlt] at hb
  exact Bool.noConfusion hb

private theorem runW_getW {ps : List specAW} {z ms y : List ℕ} (h : runW ps z ms y)
    {k : ℕ} {p : specAW} {m : ℕ} (a : ps[k]? = some p) (b : ms[k]? = some m) : okW p m := by
  induction ps generalizing z ms k with
  | nil => simp at a
  | cons p ps ih =>
    cases ms with
    | nil => simp at b
    | cons m ms =>
      rw [runW] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.1.1
      | succ k => exact ih h.2 a b

private theorem shape_runW (hA : 2 ≤ A) {W : WordW A d} (hshape : shapeW r W)
    {x : ℕ} (hx : x < d) :
    runW (shiftSpecsW A (decide (d ≤ x + r))) (onesW A) (masksW A (atW2 W x)) (onesW A) := by
  have hS : x < d - r → isS A (atW2 W x) := (hshape x hx).1
  have hB : ¬ x < d - r → atW2 W x = letterB A := (hshape x hx).2
  have hletter : isS A (atW2 W x) ∨ atW2 W x = letterB A := by
    by_cases hlt : x < d - r
    · exact Or.inl (hS hlt)
    · exact Or.inr (hB hlt)
  have hdec : decide (d ≤ x + r) = decide (atW2 W x = letterB A) := by
    by_cases hle : d ≤ x + r
    · rw [decide_eq_true hle, decide_eq_true (hB (by omega))]
    · rw [decide_eq_false hle, decide_eq_false (by
        intro he
        have hS' := hS (by omega)
        rw [he] at hS'
        exact not_isS_boundary hA hS')]
  rw [hdec]
  exact masksW_run hA _ hletter

private theorem mask_lengthW (hA : 2 ≤ A) {W : WordW A d} (hshape : shapeW r W)
    {x : ℕ} (hx : x < d) :
    (masksW A (atW2 W x)).length = (specsW A d r true x).length := by
  have h1 := runW_lengthW _ _ _ _ (shape_runW hA hshape hx)
  rw [h1, specsW_length hA true hx]
  unfold shiftSpecsW segLen
  rw [shiftSpecs_length hA]
  by_cases h : d ≤ x + r <;> simp [h]

private theorem ok_targetW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {u i s m : ℕ}
    (hu : u < hgtA A d r)
    (ok : okW (specAt A d r u) m) (hs : s < 2) (hb : m.testBit (2*i+s) = true) :
    edgeArcW (aA A d r) (bA A d r) (u + hgtA A d r*i)
        ((u + aA A d r) % hgtA A d r + hgtA A d r*(i + (specAt A d r u).2.2 - s)) s ∧
      (u + aA A d r) % hgtA A d r + hgtA A d r*(i + (specAt A d r u).2.2 - s) < nVert A d r := by
  have hi := okW_layer ok hb
  obtain ⟨hle, hlt⟩ := ok.2 i hi s hs hb
  have hU : (u + aA A d r) % hgtA A d r < hgtA A d r := Nat.mod_lt _ (by unfold hgtA; omega)
  constructor
  · exact (layerW hA hp hr hu).mpr ⟨hs, by omega⟩
  · apply (heightW_count hA hU).mpr
    have h1 : (specAt A d r u).2.1 = heightW A d r ((u + aA A d r) % hgtA A d r) := rfl
    omega

theorem reads_selectedW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) {E : edgesW A d r}
    {W : WordW A d} {M : ℕ → List ℕ} (hm : readsW A d r E true M)
    (hM : ∀ x < d, M x = masksW A (atW2 W x)) :
    ∀ u < hgtA A d r, ∀ i s, useW (A := A) (d := d) (r := r) E u i s ↔
      selectedW r W (masksW A) (colsW A d r true) u i s := by
  intro u hu i s
  constructor
  · intro huse
    obtain ⟨⟨x,k⟩, ⟨hx,hk,heu⟩, -⟩ := sourcesW hA hp hr true hu
    have hlen := (hm x hx).1
    have hkM : k < (M x).length := hlen ▸ hk
    have hMx := hM x hx
    obtain ⟨ok, hbits⟩ := (hm x hx).2 k _ (List.getElem?_eq_getElem hkM)
    have huse' : useW (A := A) (d := d) (r := r) E (colsW A d r true x k) i s := heu.symm ▸ huse
    obtain ⟨hs2, hbit⟩ := (hbits i s).mp huse'
    have hi : i < 2 * A := by
      have h1 := okW_layer ok hbit
      have h2 : (specAt A d r (colsW A d r true x k)).1 ≤ A + 1 := by
        change heightW A d r _ ≤ A + 1
        unfold heightW; split <;> omega
      omega
    have hmask : (masksW A (atW2 W x))[k]? = some ((M x)[k]'hkM) := by
      rw [← hMx]; exact List.getElem?_eq_getElem _
    exact ⟨x, hx, k, _, hmask, heu, hi, hs2, hbit⟩
  · rintro ⟨x,hx,k,m,hmask,hcut,hi2A,hs2,hbit⟩
    have hMx := hM x hx
    have hmask' : (M x)[k]? = some m := by rw [hMx]; exact hmask
    obtain ⟨-, hbits⟩ := (hm x hx).2 k m hmask'
    have key : useW (A := A) (d := d) (r := r) E (colsW A d r true x k) i s :=
      (hbits i s).mpr ⟨hs2, hbit⟩
    rwa [hcut] at key

theorem decode_wordW (hA : 2 ≤ A) {E : edgesW A d r} {M : ℕ → List ℕ}
    (hm : readsW A d r E true M)
    (sub : E ⊆ (graphW A d r).edgeFinset)
    (run : ∀ x < d, runW (shiftSpecs A (decide (d ≤ x + r))) (onesW A) (M x) (onesW A))
    (hp : 0 < r) (hr : r < d) :
    ∃ W : WordW A d, shapeW r W ∧ repW W (masksW A) E := by
  classical
  have ex : ∀ x : Fin d, ∃ l : Bits, (isS A l ∨ l = letterB A) ∧
      (l = letterB A ↔ d ≤ x.val + r) ∧ masksW A l = M x.val := by
    intro x
    obtain ⟨l, hl, -⟩ := (lettersW hA (decide (d ≤ x.val + r)) (M x.val)).mp (run x.val x.isLt)
    have hB : (l = letterB A ↔ d ≤ x.val + r) := by simpa using hl.2.1
    exact ⟨l, hl.1, hB, hl.2.2⟩
  let W : WordW A d := fun x => Classical.choose (ex x)
  have hW : ∀ x : Fin d, (isS A (W x) ∨ W x = letterB A) ∧
      (W x = letterB A ↔ d ≤ x.val + r) ∧ masksW A (W x) = M x.val :=
    fun x => Classical.choose_spec (ex x)
  have hM : ∀ x < d, M x = masksW A (atW2 W x) := by
    intro x hx
    rw [atW2_eq W hx]
    exact ((hW ⟨x,hx⟩).2.2).symm
  refine ⟨W, ?_, sub, ?_⟩
  · intro x hx
    obtain ⟨hletter, hB, -⟩ := hW ⟨x,hx⟩
    constructor
    · intro hlt
      rw [atW2_eq W hx]
      rcases hletter with hS | hBeq
      · exact hS
      · exfalso
        have hle : d ≤ x + r := hB.mp hBeq
        omega
    · intro hge
      rw [atW2_eq W hx]
      exact hB.mpr (show d ≤ x + r by omega)
  · exact reads_selectedW hA hp hr hm hM

theorem decodeW (hA : 2 ≤ A) (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (E : edgesW A d r) (h : twoW A d r E) (hi : IW A d r E) :
    ∃! W : WordW A d, shapeW r W ∧ repW W (masksW A) E := by
  obtain ⟨M, hm⟩ := reads_exists hp hr E true
  have run : ∀ x < d, runW (shiftSpecs A (decide (d ≤ x + r))) (onesW A) (M x) (onesW A) :=
    (shift_runsW hA hp hr h.1 hm).mp ⟨h, hi⟩
  obtain ⟨W, hshape, hrep⟩ := decode_wordW hA hm h.1 run hp hr
  refine ⟨W, ⟨hshape, hrep⟩, ?_⟩
  rintro W' ⟨hshape', hrep'⟩
  have eM : (fun x => masksW A (atW2 W x)) = (fun x => masksW A (atW2 W' x)) := by
    funext x
    by_cases hx : x < d
    · exact reads_unique (rep_reads hA hp hr hshape hrep)
        (rep_reads hA hp hr hshape' hrep') x hx
    · rw [atW2_out W hx, atW2_out W' hx]
  funext x
  have hmask : masksW A (atW2 W x.val) = masksW A (atW2 W' x.val) := congrFun eM x.val
  rw [atW2_eq W x.isLt, atW2_eq W' x.isLt] at hmask
  have hl (V : WordW A d) (hV : shapeW r V) : isS A (V x) ∨ V x = letterB A := by
    by_cases hlt : x.val < d - r
    · have h1 := (hV x.val x.isLt).1 hlt
      rw [atW2_eq V x.isLt] at h1
      exact Or.inl h1
    · have h2 := (hV x.val x.isLt).2 hlt
      rw [atW2_eq V x.isLt] at h2
      exact Or.inr h2
  exact (masksW_inj hA (hl W hshape) (hl W' hshape') hmask).symm

noncomputable def encW {A d r : ℕ} (W : WordW A d) : edgesW A d r := by
  classical
  exact (graphW A d r).edgeFinset.filter fun e =>
    ∃ v w : Fin (nVert A d r), e = s(v, w) ∧
      ∃ s : ℕ, edgeArcW (aA A d r) (bA A d r) v.val w.val s ∧
        selectedW r W (masksW A) (colsW A d r true)
          (v.val % hgtA A d r) (v.val / hgtA A d r) s

theorem enc_memW (hA : 2 ≤ A) (hd0 : 0 < d) (hp : 0 < r) (hr : r < d)
    {W : WordW A d} {v w : Fin (nVert A d r)} {s : ℕ}
    (harc : edgeArcW (aA A d r) (bA A d r) v.val w.val s) :
    s(v, w) ∈ encW W ↔
      ∃ s', edgeArcW (aA A d r) (bA A d r) v.val w.val s' ∧
        selectedW r W (masksW A) (colsW A d r true) (v.val % hgtA A d r) (v.val / hgtA A d r) s' := by
  have ha : 0 < aA A d r := by unfold aA; omega
  have hb : 0 < bA A d r := by unfold bA; omega
  have hab : aA A d r ≠ bA A d r := by
    have hAd : A * d = (A - 1) * d + d := hAd'' A d (by omega)
    unfold aA bA; omega
  classical
  constructor
  · intro h
    rw [encW, Finset.mem_filter] at h
    obtain ⟨_, v', w', heq, s', harc', hsel⟩ := h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨s', harc', ?_⟩
      have hs : s' = s := edgeArc_dirW ha hb harc' harc
      subst hs; exact hsel
    · exact (edgeArcW_not_swap ha hb hab harc harc').elim
  · rintro ⟨s', harc', hsel⟩
    rw [encW, Finset.mem_filter]
    exact ⟨mem_edgeFinset_of_arcW hA hd0 harc', v, w, rfl, s', harc', hsel⟩

theorem enc_useW (hA : 2 ≤ A) (hd : 2 < d) (hp : 0 < r) (hr : r < d)
    {W : WordW A d} (h : shapeW r W) :
    ∀ u < hgtA A d r, ∀ i s, useW (A := A) (d := d) (r := r) (encW W) u i s ↔
      selectedW r W (masksW A) (colsW A d r true) u i s := by
  intro u hu i s
  have hH : 0 < hgtA A d r := by unfold hgtA; omega
  constructor
  · intro huse
    obtain ⟨w, harc, fi, fj, hv, hw, he⟩ := huse
    have harc' : edgeArcW (aA A d r) (bA A d r) fi.val fj.val s := by rw [hv, hw]; exact harc
    obtain ⟨s', harcs', hsel⟩ := (enc_memW hA (by omega : 0 < d) hp hr harc').mp he
    have hss : s' = s := edgeArc_dirW (by unfold aA; omega) (by unfold bA; omega) harcs'
      (by rw [hv, hw]; exact harc)
    subst hss
    rw [hv] at hsel
    have hc := coordW_eq (H := hgtA A d r) (u := u) (i := i) hu
    simp only [coordW, Prod.mk.injEq] at hc
    rw [hc.1, hc.2] at hsel
    exact hsel
  · rintro ⟨x, hx, k, m, hmk, hcut, hi2A, hs2, hbit⟩
    have hlen := mask_lengthW hA h hx
    have hk : k < (specsW A d r true x).length := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hmk).1
    have run := shape_runW hA h hx
    have hspec := spec_lookup hA hr hx true hk
    have ok := runW_getW run hspec hmk
    have hcol : colsW A d r true x k = u := hcut
    rw [hcol] at ok
    have hi := okW_layer ok hbit
    have hvN : u + hgtA A d r * i < nVert A d r := (heightW_count hA hu).mpr hi
    obtain ⟨harc, hwN⟩ := ok_targetW hA hp hr hu ok hs2 hbit
    set v := u + hgtA A d r * i
    set w := (u + aA A d r) % hgtA A d r + hgtA A d r * (i + (specAt A d r u).2.2 - s)
    have hc := coordW_eq (H := hgtA A d r) (u := u) (i := i) hu
    simp only [coordW, Prod.mk.injEq] at hc
    refine ⟨w, harc, ⟨v, hvN⟩, ⟨w, hwN⟩, rfl, rfl, ?_⟩
    apply (enc_memW hA (by omega : 0 < d) hp hr harc).mpr
    refine ⟨s, harc, ?_⟩
    change selectedW r W (masksW A) (colsW A d r true) (v % hgtA A d r) (v / hgtA A d r) s
    rw [show v % hgtA A d r = u from hc.1, show v / hgtA A d r = i from hc.2]
    exact ⟨x, hx, k, m, hmk, hcut, hi2A, hs2, hbit⟩

theorem enc_eqW (hA : 2 ≤ A) (hd : 2 < d) (hp : 0 < r) (hr : r < d)
    {W : WordW A d} (h : shapeW r W) {E : edgesW A d r} (he : repW W (masksW A) E) :
    E = encW W := by
  classical
  have hH : 0 < hgtA A d r := by unfold hgtA; omega
  apply Finset.Subset.antisymm
  · intro e heE
    refine Sym2.ind (fun u v hm => ?_) e heE
    rw [encW, Finset.mem_filter]
    refine ⟨he.1 hm, ?_⟩
    have hadj : (graphW A d r).Adj u v := by
      have hh := he.1 hm
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hh
      exact hh
    obtain ⟨⟨b, s⟩, hor, -⟩ := (orientW hA hp hr u v).mp hadj
    have hmem : ∀ (a c : Fin (nVert A d r)), edgeArcW (aA A d r) (bA A d r) a.val c.val s →
        s(a, c) ∈ E → selectedW r W (masksW A) (colsW A d r true)
          (a.val % hgtA A d r) (a.val / hgtA A d r) s := by
      intro a c harc heE'
      have hu : a.val % hgtA A d r < hgtA A d r := Nat.mod_lt _ hH
      have huse : useW (A := A) (d := d) (r := r) E (a.val % hgtA A d r) (a.val / hgtA A d r) s := by
        refine ⟨c.val, ?_, a, c, (Nat.mod_add_div _ _).symm, rfl, heE'⟩
        show edgeArcW (aA A d r) (bA A d r) (a.val % hgtA A d r + hgtA A d r * (a.val / hgtA A d r)) c.val s
        rw [Nat.mod_add_div]; exact harc
      exact (he.2 _ hu _ _).mp huse
    cases b with
    | true =>
      simp only [↓reduceIte] at hor
      exact ⟨u, v, rfl, s, hor, hmem u v hor hm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hor
      refine ⟨v, u, Sym2.eq_swap, s, hor, hmem v u hor ?_⟩
      rwa [Sym2.eq_swap]
  · intro e heE
    refine Sym2.ind (fun u v hm => ?_) e heE
    rw [encW, Finset.mem_filter] at hm
    obtain ⟨-, u', v', heq, s, harc, hsel⟩ := hm
    have edge_of : ∀ (a c : Fin (nVert A d r)), edgeArcW (aA A d r) (bA A d r) a.val c.val s →
        selectedW r W (masksW A) (colsW A d r true) (a.val % hgtA A d r) (a.val / hgtA A d r) s →
        s(a, c) ∈ E := by
      intro a c harc hsel
      have huse : useW (A := A) (d := d) (r := r) E (a.val % hgtA A d r) (a.val / hgtA A d r) s :=
        (he.2 _ (Nat.mod_lt _ hH) _ _).mpr hsel
      obtain ⟨w, harc', fi, fj, hv, hw, heE'⟩ := huse
      have hv' : fi.val = a.val := by rw [hv, Nat.mod_add_div]
      have harc'' : edgeArcW (aA A d r) (bA A d r) a.val w s := by
        rw [← Nat.mod_add_div a.val (hgtA A d r)]; exact harc'
      have hw' : w = c.val := edgeArc_targetW (by unfold bA; omega) harc'' harc
      have hfi : fi = a := Fin.ext hv'
      have hfj : fj = c := Fin.ext (by rw [hw, hw'])
      rw [← hfi, ← hfj]
      exact heE'
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edge_of u v harc hsel
    · rw [Sym2.eq_swap]; exact edge_of v u harc hsel

theorem encodeW (hA : 2 ≤ A) (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (W : WordW A d) (h : shapeW r W) :
    ∃! E : edgesW A d r, repW W (masksW A) E ∧ twoW A d r E ∧ IW A d r E := by
  classical
  let E : edgesW A d r := encW W
  have hsub : E ⊆ (graphW A d r).edgeFinset := by
    intro e he
    change e ∈ encW W at he
    rw [encW, Finset.mem_filter] at he
    exact he.1
  have hrep : repW W (masksW A) E := ⟨hsub, enc_useW hA hd hp hr h⟩
  have hreads := rep_reads hA hp hr h hrep
  have hrun : ∀ x < d, runW (shiftSpecs A (decide (d ≤ x + r))) (onesW A)
      (masksW A (atW2 W x)) (onesW A) := fun x hx => shape_runW hA h hx
  have hTI := (shift_runsW hA hp hr hsub hreads).mpr hrun
  refine ⟨E, ⟨hrep, hTI.1, hTI.2⟩, ?_⟩
  rintro E' ⟨hrep', -, -⟩
  exact enc_eqW hA hd hp hr h hrep'

#print axioms reads_selectedW
#print axioms decode_wordW
#print axioms enc_memW
#print axioms enc_useW
#print axioms enc_eqW
#print axioms edgeArc_dirW
#print axioms edgeArc_targetW
#print axioms decodeW
#print axioms encodeW
end ConjAW
