import Proofs.Conj5W_Graph
import Proofs.Conj5W_Local
import Proofs.Conj5W_Masks

/-!
# Beluhov Conjecture 4, α = 5: the codec (group G)

`w5_decode` and `w5_encode`: the two directions of `w5Edges ≃ w5Word`.
Mirrors `Conj4W_Codec.lean` with a=4d+r, b=5d+r, H=9d+2r, B=126.
-/

namespace Leaper
open Finset
variable {d r : ℕ}

/-- 掩码的高位为零，故 `w5Use` 的层号受源高限制。 -/
private theorem w5OK_layer {p : w5Spec} {m i s : ℕ} (ok : w5OK p m) (hb : m.testBit (2*i+s) = true) :
    i < p.1 := by
  by_contra h
  have hge : 2*p.1 ≤ 2*i+s := by omega
  have hlt : m < 2^(2*i+s) := lt_of_lt_of_le ok.1 (Nat.pow_le_pow_right (by decide) hge)
  rw [Nat.testBit_lt_two_pow hlt] at hb
  exact Bool.noConfusion hb

/-- `w5Reads` 的读回就是 `w5Selected`：正向用位高上界，反向用 `w5_sources` 定位。 -/
theorem w5_reads_selected (hp : 0 < r) (hr : r < d) {E : w5Edges d r} {W : w5Word d}
    {M : ℕ → List ℕ} (hm : w5Reads d r E true M)
    (hM : ∀ x < d, M x = w5Masks (w5At W x)) :
    ∀ u < 9*d+2*r, ∀ i s, w5Use (d:=d) (r:=r) E u i s ↔ w5Selected r W u i s := by
  intro u hu i s
  constructor
  · intro huse
    obtain ⟨⟨x,k⟩, ⟨hx,hk,heu⟩, -⟩ := w5_sources hp hr true hu
    have hlen := (hm x hx).1
    have hkM : k < (M x).length := hlen ▸ hk
    have hMx := hM x hx
    obtain ⟨ok, hbits⟩ := (hm x hx).2 k _ (List.getElem?_eq_getElem hkM)
    have huse' : w5Use (d:=d) (r:=r) E (w5Cols true d r x k) i s := heu.symm ▸ huse
    obtain ⟨hs2, hbit⟩ := (hbits i s).mp huse'
    have hi : i < 6 := by
      have h1 := w5OK_layer ok hbit
      have h2 : (w5SpecAt d r (w5Cols true d r x k)).1 ≤ 6 := by
        unfold w5SpecAt; split <;> omega
      omega
    have hmask : (w5Masks (w5At W x))[k]? = some ((M x)[k]'(by omega : k < (M x).length)) := by
      rw [← hMx]; exact List.getElem?_eq_getElem _
    exact ⟨x, hx, k, _, hmask, heu, hi, hs2, hbit⟩
  · rintro ⟨x,hx,k,m,hmask,hcut,hi6,hs2,hbit⟩
    have hMx := hM x hx
    have hmask' : (M x)[k]? = some m := by rw [hMx]; exact hmask
    obtain ⟨-, hbits⟩ := (hm x hx).2 k m hmask'
    have key : w5Use (d:=d) (r:=r) E (w5Cut d r x k) i s := (hbits i s).mpr ⟨hs2, hbit⟩
    rwa [hcut] at key

/-- 由 `w5Shift` 上唯一字母构造的词：逐位取 `M x` 的字母。 -/
theorem w5_decode_word {E : w5Edges d r} {M : ℕ → List ℕ} (hm : w5Reads d r E true M)
    (sub : E ⊆ (w5Graph d r).edgeFinset)
    (run : ∀ x < d, w5Run (w5Shift (decide (d ≤ x+r))) w5One (M x) w5One) (hp : 0 < r) (hr : r < d) :
    ∃ W : w5Word d, w5Shape r W ∧ w5RepE r W E := by
  classical
  have ex : ∀ x : Fin d, ∃ l : w5Letter, decide (l = 126) = decide (d ≤ x.val+r) ∧
      w5Masks l = M x.val := by
    intro x
    obtain ⟨l, hl, -⟩ := (w5_letters _ _).mp (run x.val x.isLt)
    exact ⟨l, hl⟩
  let W : w5Word d := fun x => Classical.choose (ex x)
  have hW : ∀ x : Fin d, decide (W x = 126) = decide (d ≤ x.val+r) ∧ w5Masks (W x) = M x.val :=
    fun x => Classical.choose_spec (ex x)
  have hM : ∀ x < d, M x = w5Masks (w5At W x) := by
    intro x hx
    have e : w5At W x = W ⟨x,hx⟩ := dif_pos hx
    rw [e, ← (hW ⟨x,hx⟩).2]
  refine ⟨W, ?_, sub, ?_⟩
  · intro x hx
    have e : w5At W x = W ⟨x,hx⟩ := dif_pos hx
    have h1 := (hW ⟨x,hx⟩).1
    rw [e]
    constructor
    · intro h126
      rw [h126] at h1
      simp only [decide_true] at h1
      exact of_decide_eq_true h1.symm
    · intro hle
      rw [decide_eq_true hle] at h1
      exact of_decide_eq_true h1
  · exact w5_reads_selected hp hr hm hM

theorem w5_decode (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (E : w5Edges d r) (h : w5Two d r E) (hi : w5I d r E) :
    ∃! W : w5Word d, w5Shape r W ∧ w5RepE r W E := by
  obtain ⟨M, hm⟩ := w5_read_exists hp hr E true
  have run : ∀ x < d, w5Run (w5Shift (decide (d ≤ x+r))) w5One (M x) w5One :=
    (w5_shift_runs hp hr h.1 hm).mp ⟨h, hi⟩
  obtain ⟨W, hshape, hrep⟩ := w5_decode_word hm h.1 run hp hr
  refine ⟨W, ⟨hshape, hrep⟩, ?_⟩
  rintro W' ⟨hshape', hrep'⟩
  have eM : (fun x => w5Masks (w5At W x)) = (fun x => w5Masks (w5At W' x)) := by
    funext x
    by_cases hx : x < d
    · exact w5_read_unique (w5_rep_reads hp hr hshape hrep)
        (w5_rep_reads hp hr hshape' hrep') x hx
    · have e0 : w5At W x = 126 := by unfold w5At; rw [dif_neg hx]
      have e1 : w5At W' x = 126 := by unfold w5At; rw [dif_neg hx]
      rw [e0, e1]
  funext x
  have : w5Masks (w5At W x.val) = w5Masks (w5At W' x.val) := congrFun eM x.val
  have e0 : w5At W x.val = W x := by unfold w5At; rw [dif_pos x.isLt]
  have e1 : w5At W' x.val = W' x := by unfold w5At; rw [dif_pos x.isLt]
  rw [e0, e1] at this
  exact w5_masks_inj this.symm

/-! ## 编码：由词筛边 -/

/-- 模板 `w5Specs true` 上的 Run 取自 `w5_letters`。 -/
private theorem w5_shape_run {W : w5Word d} (hshape : w5Shape r W) {x : ℕ} (hx : x < d) :
    w5Run (w5Shift (decide (d ≤ x+r))) w5One (w5Masks (w5At W x)) w5One := by
  apply (w5_letters (decide (d ≤ x+r)) (w5Masks (w5At W x))).mpr
  refine ⟨w5At W x, ⟨?_, rfl⟩, ?_⟩
  · by_cases h : d ≤ x + r
    · rw [decide_eq_true h]; exact decide_eq_true ((hshape x hx).mpr h)
    · rw [decide_eq_false h]
      exact decide_eq_false (fun h126 => h ((hshape x hx).mp h126))
  · intro l' hl'
    exact w5_masks_inj hl'.2

/-- Run 中第 `k` 行的 `w5OK`。 -/
private theorem w5Run_get {ps : List w5Spec} {z ms y : List ℕ} (h : w5Run ps z ms y)
    {k : ℕ} {p : w5Spec} {m : ℕ} (a : ps[k]? = some p) (b : ms[k]? = some m) : w5OK p m := by
  induction ps generalizing z ms k with
  | nil => simp at a
  | cons p ps ih =>
    cases ms with
    | nil => simp at b
    | cons m ms =>
      rw [w5Run] at h
      cases k with
      | zero => simp at a b; subst_vars; exact h.1.1
      | succ k => exact ih h.2 a b

private theorem w5EdgeArc_target {a b : ℕ} (hb : 0 < b) {v w1 w2 s : ℕ}
    (h1 : w5EdgeArc a b v w1 s) (h2 : w5EdgeArc a b v w2 s) : w1 = w2 := by
  unfold w5EdgeArc at h1 h2; omega

private theorem w5EdgeArc_dir {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {v w s1 s2 : ℕ}
    (h1 : w5EdgeArc a b v w s1) (h2 : w5EdgeArc a b v w s2) : s1 = s2 := by
  unfold w5EdgeArc at h1 h2; omega

private theorem w5EdgeArc_not_swap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {v w s1 s2 : ℕ}
    (h1 : w5EdgeArc a b v w s1) (h2 : w5EdgeArc a b w v s2) : False := by
  unfold w5EdgeArc at h1 h2; omega

private theorem w5Adj_of_arc {d r : ℕ} (hd : 0 < d) {v w : Fin (w5N d r)} {s : ℕ}
    (h : w5EdgeArc (4*d+r) (5*d+r) v.val w.val s) : (w5Graph d r).Adj v w := by
  rw [w5Graph, piGraph_adj]
  unfold w5EdgeArc at h
  rcases h with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · exact ⟨by omega, Or.inl e⟩
  · exact ⟨by omega, Or.inr (Or.inr (Or.inr e))⟩

private theorem w5_mem_edgeFinset {d r : ℕ} (hd : 0 < d) {v w : Fin (w5N d r)} {s : ℕ}
    (h : w5EdgeArc (4*d+r) (5*d+r) v.val w.val s) : s(v,w) ∈ (w5Graph d r).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact w5Adj_of_arc hd h

/-- 词 `W` 选中的边集：边在规范方向 `v → w` 上满足 `w5EdgeArc`，且源坐标被选中。 -/
noncomputable def w5Enc (d r : ℕ) (W : w5Word d) : w5Edges d r := by
  classical
  exact (w5Graph d r).edgeFinset.filter fun e =>
    ∃ v w : Fin (w5N d r), e = s(v,w) ∧
      ∃ s : ℕ, w5EdgeArc (4*d+r) (5*d+r) v.val w.val s ∧
        w5Selected r W (v.val % (9*d+2*r)) (v.val / (9*d+2*r)) s

private theorem w5Enc_mem {d r : ℕ} (hd : 0 < d) {W : w5Word d}
    {v w : Fin (w5N d r)} {s : ℕ}
    (harc : w5EdgeArc (4*d+r) (5*d+r) v.val w.val s) :
    s(v,w) ∈ w5Enc d r W ↔
      ∃ s', w5EdgeArc (4*d+r) (5*d+r) v.val w.val s' ∧
        w5Selected r W (v.val % (9*d+2*r)) (v.val / (9*d+2*r)) s' := by
  have ha : 0 < 4*d+r := by omega
  have hb : 0 < 5*d+r := by omega
  have hab : 4*d+r ≠ 5*d+r := by omega
  classical
  constructor
  · intro h
    rw [w5Enc, Finset.mem_filter] at h
    obtain ⟨_, v', w', heq, s', harc', hsel⟩ := h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨s', harc', ?_⟩
      have hs : s' = s := w5EdgeArc_dir ha hb harc' harc
      subst hs; exact hsel
    · exact (w5EdgeArc_not_swap ha hb hab harc harc').elim
  · rintro ⟨s', harc', hsel⟩
    rw [w5Enc, Finset.mem_filter]
    exact ⟨w5_mem_edgeFinset hd harc', v, w, rfl, s', harc', hsel⟩

/-- `w5OK` 给出的靶层落在靶列高度内，故靶点在 `Fin N` 中。 -/
private theorem w5_ok_target {d r u i s m : ℕ} (hp : 0 < r) (hr : r < d) (hu : u < 9*d+2*r)
    (ok : w5OK (w5SpecAt d r u) m) (hs : s < 2) (hb : m.testBit (2*i+s) = true) :
    w5EdgeArc (4*d+r) (5*d+r) (u+(9*d+2*r)*i)
        ((u+(4*d+r))%(9*d+2*r)+(9*d+2*r)*(i + (w5SpecAt d r u).2.2 - s)) s ∧
      (u+(4*d+r))%(9*d+2*r)+(9*d+2*r)*(i + (w5SpecAt d r u).2.2 - s) < w5N d r := by
  have hi := w5OK_layer ok hb
  obtain ⟨hle, hlt⟩ := ok.2 i hi s hs hb
  have hU : (u+(4*d+r))%(9*d+2*r) < 9*d+2*r := Nat.mod_lt _ (by omega)
  constructor
  · exact (w5_layer hp hr hu).mpr ⟨hs, by omega⟩
  · apply (w5_height hU).mpr
    have h1 : (w5SpecAt d r u).2.1 = (if (u+(4*d+r))%(9*d+2*r) < 4*d then 6 else 5) := rfl
    omega

private theorem w5Shape_mask_len {d r : ℕ} {W : w5Word d} (hshape : w5Shape r W) {x : ℕ}
    (hx : x < d) :
    (w5Masks (w5At W x)).length = (w5Specs true d r x).length := by
  have e : decide (w5At W x = 126) = decide (d ≤ x+r) := by
    apply Bool.eq_iff_iff.mpr; simpa using hshape x hx
  rw [w5_size, e]; rfl

private theorem w5Enc_use {d r : ℕ} (hd : 2 < d) (hp : 0 < r) (hr : r < d)
    {W : w5Word d} (hshape : w5Shape r W) :
    ∀ u < 9*d+2*r, ∀ i s, w5Use (d:=d) (r:=r) (w5Enc d r W) u i s ↔ w5Selected r W u i s := by
  intro u hu i s
  have hH : 0 < 9*d+2*r := by omega
  constructor
  · intro huse
    obtain ⟨w, harc, fi, fj, hv, hw, he⟩ := huse
    have harc' : w5EdgeArc (4*d+r) (5*d+r) fi.val fj.val s := by rw [hv, hw]; exact harc
    obtain ⟨s', harcs', hsel⟩ := (w5Enc_mem (d:=d) (r:=r) (by omega) harc').mp he
    have hss : s' = s := w5EdgeArc_dir (by omega) (by omega) harcs' (by rw [hv, hw]; exact harc)
    subst hss
    rw [hv] at hsel
    have hc := w5_coord (H := 9*d+2*r) (u := u) (i := i) hu
    simp only [w5Coord, Prod.mk.injEq] at hc
    rw [hc.1, hc.2] at hsel
    exact hsel
  · rintro ⟨x, hx, k, m, hmk, hcut, hi6, hs2, hbit⟩
    have hlen := w5Shape_mask_len hshape hx
    have hk : k < (w5Specs true d r x).length := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hmk).1
    have run := w5_shape_run hshape hx
    have hspec := w5_spec_lookup hr hx true hk
    have ok := w5Run_get run hspec hmk
    have hcol : w5Cols true d r x k = u := hcut
    rw [hcol] at ok
    have hi := w5OK_layer ok hbit
    have hvN : u + (9*d+2*r)*i < w5N d r := (w5_height hu).mpr hi
    obtain ⟨harc, hwN⟩ := w5_ok_target hp hr hu ok hs2 hbit
    set v := u + (9*d+2*r)*i
    set w := (u+(4*d+r))%(9*d+2*r) + (9*d+2*r)*(i + (w5SpecAt d r u).2.2 - s)
    have hc := w5_coord (H := 9*d+2*r) (u := u) (i := i) hu
    simp only [w5Coord, Prod.mk.injEq] at hc
    refine ⟨w, harc, ⟨v, hvN⟩, ⟨w, hwN⟩, rfl, rfl, ?_⟩
    apply (w5Enc_mem (d:=d) (r:=r) (by omega) harc).mpr
    refine ⟨s, harc, ?_⟩
    change w5Selected r W (v % (9*d+2*r)) (v / (9*d+2*r)) s
    rw [show v % (9*d+2*r) = u from hc.1, show v / (9*d+2*r) = i from hc.2]
    exact ⟨x, hx, k, m, hmk, hcut, hi6, hs2, hbit⟩

/-- 边集由词唯一决定：同一定向与固定源、方向唯一决定靶点。 -/
private theorem w5Enc_eq {d r : ℕ} (hd : 2 < d) (hp : 0 < r) (hr : r < d)
    {W : w5Word d} (hshape : w5Shape r W) {E' : w5Edges d r} (hrep' : w5RepE r W E') :
    E' = w5Enc d r W := by
  classical
  have hH : 0 < 9*d+2*r := by omega
  apply Finset.Subset.antisymm
  · intro e he
    refine Sym2.ind (fun u v he => ?_) e he
    rw [w5Enc, Finset.mem_filter]
    refine ⟨hrep'.1 he, ?_⟩
    have hadj : (w5Graph d r).Adj u v := by
      have h := hrep'.1 he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h
      exact h
    obtain ⟨⟨b, s⟩, hor, -⟩ := (w5_orient hp hr u v).mp hadj
    have hmem : ∀ (a c : Fin (w5N d r)), w5EdgeArc (4*d+r) (5*d+r) a.val c.val s →
        s(a, c) ∈ E' → w5Selected r W (a.val % (9*d+2*r)) (a.val / (9*d+2*r)) s := by
      intro a c harc heE
      have hu : a.val % (9*d+2*r) < 9*d+2*r := Nat.mod_lt _ hH
      have huse : w5Use (d:=d) (r:=r) E' (a.val % (9*d+2*r)) (a.val / (9*d+2*r)) s := by
        refine ⟨c.val, ?_, a, c, (Nat.mod_add_div _ _).symm, rfl, heE⟩
        show w5EdgeArc (4*d+r) (5*d+r) (a.val % (9*d+2*r) + (9*d+2*r)*(a.val / (9*d+2*r))) c.val s
        rw [Nat.mod_add_div]; exact harc
      exact (hrep'.2 _ hu _ _).mp huse
    cases b with
    | true =>
      simp only [↓reduceIte] at hor
      exact ⟨u, v, rfl, s, hor, hmem u v hor he⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hor
      refine ⟨v, u, Sym2.eq_swap, s, hor, hmem v u hor ?_⟩
      rwa [Sym2.eq_swap]
  · intro e he
    refine Sym2.ind (fun u v he => ?_) e he
    rw [w5Enc, Finset.mem_filter] at he
    obtain ⟨-, u', v', heq, s, harc, hsel⟩ := he
    have edge_of : ∀ (a c : Fin (w5N d r)), w5EdgeArc (4*d+r) (5*d+r) a.val c.val s →
        w5Selected r W (a.val % (9*d+2*r)) (a.val / (9*d+2*r)) s → s(a,c) ∈ E' := by
      intro a c harc hsel
      have huse : w5Use (d:=d) (r:=r) E' (a.val % (9*d+2*r)) (a.val / (9*d+2*r)) s :=
        (hrep'.2 _ (Nat.mod_lt _ hH) _ _).mpr hsel
      obtain ⟨w, harc', fi, fj, hv, hw, heE⟩ := huse
      have hv' : fi.val = a.val := by rw [hv, Nat.mod_add_div]
      have harc'' : w5EdgeArc (4*d+r) (5*d+r) a.val w s := by
        rw [← Nat.mod_add_div a.val (9*d+2*r)]; exact harc'
      have hw' : w = c.val := w5EdgeArc_target (by omega) harc'' harc
      have hfi : fi = a := Fin.ext hv'
      have hfj : fj = c := Fin.ext (by rw [hw, hw'])
      rw [← hfi, ← hfj]
      exact heE
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edge_of u v harc hsel
    · rw [Sym2.eq_swap]; exact edge_of v u harc hsel

theorem w5_encode (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (W : w5Word d) (h : w5Shape r W) :
    ∃! E : w5Edges d r, w5RepE r W E ∧ w5Two d r E ∧ w5I d r E := by
  classical
  let E := w5Enc d r W
  have hsub : E ⊆ (w5Graph d r).edgeFinset := by
    intro e he
    change e ∈ w5Enc d r W at he
    rw [w5Enc, Finset.mem_filter] at he
    exact he.1
  have hrep : w5RepE r W E := ⟨hsub, w5Enc_use hd hp hr h⟩
  have hreads := w5_rep_reads hp hr h hrep
  have hrun : ∀ x < d, w5Run (w5Shift (decide (d ≤ x+r))) w5One
      (w5Masks (w5At W x)) w5One := fun x hx => w5_shape_run h hx
  have hTI := (w5_shift_runs hp hr hsub hreads).mpr hrun
  refine ⟨E, ⟨hrep, hTI.1, hTI.2⟩, ?_⟩
  rintro E' ⟨hrep', -, -⟩
  exact w5Enc_eq hd hp hr h hrep'

#print axioms w5_decode
#print axioms w5_encode
end Leaper
