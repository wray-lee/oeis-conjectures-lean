import Proofs.LehmerHomomesy_Projection
import Proofs.LehmerHomomesy_WitnessData
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Bridge between the pure-`Nat` computations in `LehmerHomomesy.WitnessData` and
the frozen `Equiv.Perm (Fin n)` definitions in `LehmerHomomesy` for
`r221-lehmer-homomesy` (Elder et al. 2024, Problem 4.36).

`decodePerm` is built by one-step prefix insertion (`insertFirst`), mirroring
`WitnessData.decode`. Every other step is a direct list/finset induction.
-/

namespace LehmerHomomesy

open scoped BigOperators

/-- Explicit inverse of the Lehmer code map, built by prefix insertion. -/
noncomputable def decodePerm : (n : ℕ) → LehmerCode n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | n + 1, c => insertFirst ⟨(c 0).1, by simpa using (c 0).2⟩
      (decodePerm n (fun j =>
        ⟨(c j.succ).1, by have h := (c j.succ).2; simp only [Fin.val_succ] at h; omega⟩))

theorem lehmerCodeOf_decodePerm (n : ℕ) (c : LehmerCode n) :
    lehmerCodeOf (decodePerm n c) = c := by
  induction n with
  | zero =>
    funext i
    exact i.elim0
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      let x0 : Fin (n + 1) := ⟨(c 0).1, by simpa using (c 0).2⟩
      let c' : LehmerCode n := fun j =>
        ⟨(c j.succ).1, by have h := (c j.succ).2; simp only [Fin.val_succ] at h; omega⟩
      change (lehmerCodeOf (insertFirst x0 (decodePerm n c')) 0).1 = (c 0).1
      rw [lehmerCodeOf_insertFirst_zero]
    · apply Fin.ext
      let x0 : Fin (n + 1) := ⟨(c 0).1, by simpa using (c 0).2⟩
      let c' : LehmerCode n := fun j =>
        ⟨(c j.succ).1, by have h := (c j.succ).2; simp only [Fin.val_succ] at h; omega⟩
      change (lehmerCodeOf (insertFirst x0 (decodePerm n c')) j.succ).1 = (c j.succ).1
      rw [lehmerCodeOf_insertFirst_succ, ih c']

theorem lehmerEquiv_symm_apply (n : ℕ) (c : LehmerCode n) :
    (lehmerEquiv n).symm c = decodePerm n c := by
  apply (lehmerEquiv n).injective
  simp only [Equiv.apply_symm_apply, lehmerEquiv_apply]
  exact (lehmerCodeOf_decodePerm n c).symm

/-- The one-line permutation list of `sigma`. -/
def permList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i : Fin n => (σ i).1)

/-- The entries of a Lehmer code as a plain `Nat` list. -/
def codeList {n : ℕ} (c : LehmerCode n) : List ℕ :=
  List.ofFn (fun i : Fin n => (c i).1)

theorem permList_length {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permList σ).length = n := List.length_ofFn

theorem codeList_length {n : ℕ} (c : LehmerCode n) :
    (codeList c).length = n := List.length_ofFn

theorem list_getD_eq_getElem {α : Type*} (l : List α) :
    ∀ (i : ℕ) (d : α) (hi : i < l.length), l.getD i d = l[i] := by
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons _ _ ih =>
    intro i d hi
    cases i with
    | zero => rfl
    | succ i => exact ih i d (by simpa using hi)

theorem list_getD_eq_default {α : Type*} (l : List α) :
    ∀ (i : ℕ) (d : α), l.length ≤ i → l.getD i d = d := by
  induction l with
  | nil => intro i _ _; cases i <;> rfl
  | cons _ _ ih =>
    intro i d hi
    cases i with
    | zero => simp at hi
    | succ i => exact ih i d (by simpa using hi)

theorem getD_permList {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < n) :
    (permList σ).getD i 0 = (σ ⟨i, hi⟩).1 := by
  rw [permList, list_getD_eq_getElem _ i 0 (by rw [List.length_ofFn]; exact hi),
    List.getElem_ofFn]

theorem getD_codeList {n : ℕ} (c : LehmerCode n) (i : ℕ) (hi : i < n) :
    (codeList c).getD i 0 = (c ⟨i, hi⟩).1 := by
  rw [codeList, list_getD_eq_getElem _ i 0 (by rw [List.length_ofFn]; exact hi),
    List.getElem_ofFn]

theorem getLastD_permList {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (permList σ).getLastD 0 = (σ ⟨n - 1, by omega⟩).1 := by
  have hlast : ∀ (l : List ℕ), l.getLastD 0 = l.getD (l.length - 1) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs => exact ih
  rw [hlast (permList σ), permList_length σ]
  exact getD_permList σ (n - 1) (by omega)

/-- `WitnessData.eraseIdx` commutes with `List.map`. -/
theorem eraseIdx_map (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (d : ℕ), WitnessData.eraseIdx (l.map f) d =
      (WitnessData.eraseIdx l d).map f
  | [], _ => rfl
  | _ :: xs, 0 => rfl
  | x :: xs, d + 1 => by simp [WitnessData.eraseIdx, eraseIdx_map f xs d]

theorem eraseIdx_length_of_lt : ∀ (l : List ℕ) (d : ℕ),
    d < l.length → (WitnessData.eraseIdx l d).length = l.length - 1
  | [], _, hd => by simp at hd
  | _ :: xs, 0, _ => by simp [WitnessData.eraseIdx]
  | x :: xs, d + 1, hd => by
    have hd' : d < xs.length := by simpa using hd
    have ih := eraseIdx_length_of_lt xs d hd'
    simp only [WitnessData.eraseIdx, List.length_cons] at *
    omega

theorem eraseIdx_length_le (l : List ℕ) (d : ℕ) :
    (WitnessData.eraseIdx l d).length ≤ l.length := by
  induction l generalizing d with
  | nil => simp [WitnessData.eraseIdx]
  | cons x xs ih =>
    cases d with
    | zero => simp [WitnessData.eraseIdx]
    | succ d =>
      have := ih d
      simp only [WitnessData.eraseIdx, List.length_cons]
      omega

theorem eraseIdx_getElem : ∀ (l : List ℕ) (k i : ℕ) (hk : k < l.length)
    (hi : i < (WitnessData.eraseIdx l k).length),
    (WitnessData.eraseIdx l k)[i] =
      l[if i < k then i else i + 1]'(by
        rw [eraseIdx_length_of_lt l k hk] at hi
        split_ifs <;> omega)
  | [], _, _, hk, _ => by simp at hk
  | _ :: xs, 0, i, _, hi => by
    simp only [WitnessData.eraseIdx, Nat.not_lt_zero, ↓reduceIte, List.getElem_cons_succ]
  | x :: xs, k + 1, 0, _, _ => by
    simp [WitnessData.eraseIdx]
  | x :: xs, k + 1, i + 1, hk, hi => by
    have hk' : k < xs.length := by simpa using hk
    have hi' : i < (WitnessData.eraseIdx xs k).length := by
      simpa [WitnessData.eraseIdx] using hi
    simp only [WitnessData.eraseIdx, List.getElem_cons_succ]
    rw [eraseIdx_getElem xs k i hk' hi']
    by_cases hlt : i < k
    · simp [hlt]
    · simp [hlt]

theorem getD_map_of_lt' {α β : Type*} (f : α → β) (dflt : α) (l : List α) (d : ℕ)
    (hd : d < l.length) :
    (l.map f).getD d (f dflt) = f (l.getD d dflt) := by
  rw [list_getD_eq_getElem _ d _ (by simpa using hd), list_getD_eq_getElem _ d _ hd,
    List.getElem_map]

theorem decodeAux_cons_of_ne_nil {avail : List ℕ} (hne : avail ≠ []) (d : ℕ) (ds : List ℕ) :
    WitnessData.decodeAux avail (d :: ds) =
      avail.getD d 0 :: WitnessData.decodeAux (WitnessData.eraseIdx avail d) ds := by
  cases avail with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- `WitnessData.decodeAux` commutes with `List.map` under the strong Lehmer
bound `c[i] < avail.length - i` at every position. -/
theorem decodeAux_map (f : ℕ → ℕ) :
    ∀ (avail c : List ℕ),
      c.length ≤ avail.length →
      (∀ i (hi : i < c.length), c[i] < avail.length - i) →
      WitnessData.decodeAux (avail.map f) c =
        (WitnessData.decodeAux avail c).map f := by
  intro avail c
  induction c generalizing avail with
  | nil => intro _ _; cases avail <;> rfl
  | cons d ds ih =>
    intro hlen hbound
    have hd : d < avail.length := by
      have h0 := hbound 0 (by simp)
      simpa using h0
    have hne : avail ≠ [] := by
      intro h; subst h; simp at hd
    have hne' : avail.map f ≠ [] := by
      intro h; exact hne (List.map_eq_nil_iff.mp h)
    have hlen' : ds.length ≤ (WitnessData.eraseIdx avail d).length := by
      rw [eraseIdx_length_of_lt avail d hd]
      simp only [List.length_cons] at hlen
      omega
    have hbound' : ∀ i (hi : i < ds.length),
        ds[i] < (WitnessData.eraseIdx avail d).length - i := by
      intro i hi
      rw [eraseIdx_length_of_lt avail d hd]
      have h := hbound (i + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at h
      omega
    rw [decodeAux_cons_of_ne_nil hne', decodeAux_cons_of_ne_nil hne, List.map_cons]
    have hget : (avail.map f).getD d 0 = f (avail.getD d 0) := by
      rw [list_getD_eq_getElem _ d 0 (by rw [List.length_map]; exact hd),
        list_getD_eq_getElem _ d 0 hd, List.getElem_map]
    rw [hget, eraseIdx_map f avail d,
      ih (WitnessData.eraseIdx avail d) hlen' hbound']

theorem succAbove_val (n : ℕ) (x : Fin (n + 1)) (v : ℕ) (hv : v < n) :
    (x.succAbove ⟨v, hv⟩).1 = if v < x.1 then v else v + 1 := by
  by_cases hlt : v < x.1
  · rw [if_pos hlt]
    have hcast : (⟨v, hv⟩ : Fin n).castSucc < x := hlt
    rw [Fin.succAbove_of_castSucc_lt x ⟨v, hv⟩ hcast]
    rfl
  · rw [if_neg hlt]
    have hle : x ≤ (⟨v, hv⟩ : Fin n).castSucc := by
      change x.1 ≤ v
      omega
    rw [Fin.succAbove_of_le_castSucc x ⟨v, hv⟩ hle]
    rfl

/-- Erasing `x.1` from `List.range (n + 1)` gives the `succAbove` image list. -/
theorem eraseIdx_range_succ (n : ℕ) (x : Fin (n + 1)) :
    WitnessData.eraseIdx (List.range (n + 1)) x.1 =
      (List.range n).map (fun v => if v < x.1 then v else v + 1) := by
  apply List.ext_getElem
  · rw [eraseIdx_length_of_lt _ _ (by simp [x.2]), List.length_range, List.length_map,
      List.length_range]
    omega
  · intro i hi1 hi2
    rw [eraseIdx_getElem _ _ _ (by simp [x.2]) hi1, List.getElem_range, List.getElem_map,
      List.getElem_range]

theorem permList_insertFirst {n : ℕ} (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    permList (insertFirst x τ) =
      x.1 :: (permList τ).map (fun v => if v < x.1 then v else v + 1) := by
  rw [permList, List.ofFn_succ, insertFirst_zero]
  congr 1
  rw [permList, List.map_ofFn]
  congr 1
  funext j
  rw [insertFirst_succ]
  exact succAbove_val n x (τ j).1 (τ j).2

theorem ofFn_head_bound {n : ℕ} (c : LehmerCode (n + 1))
    (avail : List ℕ) (havail : avail.length = n) :
    ∀ i (hi : i < (List.ofFn (fun j : Fin n => (c j.succ).1)).length),
      (List.ofFn (fun j : Fin n => (c j.succ).1))[i] < avail.length - i := by
  intro i hi
  rw [List.length_ofFn] at hi
  rw [havail, List.getElem_ofFn]
  have hb := (c (⟨i, hi⟩ : Fin n).succ).2
  simp only [Fin.val_succ] at hb
  omega

theorem permList_decodePerm (n : ℕ) (c : LehmerCode n) :
    permList (decodePerm n c) = WitnessData.decode n (codeList c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let x0 : Fin (n + 1) := ⟨(c 0).1, by simpa using (c 0).2⟩
    let c' : LehmerCode n := fun j =>
      ⟨(c j.succ).1, by have h := (c j.succ).2; simp only [Fin.val_succ] at h; omega⟩
    have hcode : codeList c =
        ((c 0).1) :: (List.ofFn (fun j : Fin n => (c j.succ).1)) := by
      rw [codeList, List.ofFn_succ]
    have hdecode : WitnessData.decode (n + 1) (codeList c) =
        (c 0).1 :: WitnessData.decodeAux
          (WitnessData.eraseIdx (List.range (n + 1)) (c 0).1)
          (List.ofFn (fun j : Fin n => (c j.succ).1)) := by
      rw [hcode]
      change WitnessData.decodeAux (List.range (n + 1))
          ((c 0).1 :: List.ofFn (fun j : Fin n => (c j.succ).1)) = _
      rw [decodeAux_cons_of_ne_nil (by simp)]
      have hget : (List.range (n + 1)).getD (c 0).1 0 = (c 0).1 := by
        rw [list_getD_eq_getElem _ _ 0 (by rw [List.length_range]; exact x0.2),
          List.getElem_range]
      rw [hget]
    have htailcode : codeList c' =
        List.ofFn (fun j : Fin n => (c j.succ).1) := rfl
    have hbound : ∀ i (hi : i < (List.ofFn (fun j : Fin n => (c j.succ).1)).length),
        (List.ofFn (fun j : Fin n => (c j.succ).1))[i] <
          (List.range n).length - i := by
      intro i hi
      exact ofFn_head_bound (n := n) c (List.range n) (List.length_range) i hi
    have hlenle : (List.ofFn (fun j : Fin n => (c j.succ).1)).length ≤
        (List.range n).length := by
      rw [List.length_range, List.length_ofFn]
    have hmain : WitnessData.decodeAux
        ((List.range n).map (fun v => if v < (c 0).1 then v else v + 1))
        (List.ofFn (fun j : Fin n => (c j.succ).1)) =
        (WitnessData.decodeAux (List.range n)
          (List.ofFn (fun j : Fin n => (c j.succ).1))).map
          (fun v => if v < (c 0).1 then v else v + 1) :=
      decodeAux_map _ _ _ hlenle hbound
    change permList (insertFirst x0 (decodePerm n c')) = _
    rw [permList_insertFirst, hdecode]
    congr 1
    rw [eraseIdx_range_succ n x0, hmain, ih c', htailcode]
    rfl

/-- Length of the list code rotation. -/
theorem rotCodeAux_length (l : List ℕ) : ∀ m : ℕ,
    (WitnessData.rotCodeAux l m).length = l.length := by
  intro m
  induction l generalizing m with
  | nil => rfl
  | cons _ _ ih => simp [WitnessData.rotCodeAux, ih]

theorem rotCodeAux_getElem (l : List ℕ) : ∀ (m d : ℕ)
    (hd : d < (WitnessData.rotCodeAux l m).length),
    (WitnessData.rotCodeAux l m)[d] =
      ((l[d]'(by rw [rotCodeAux_length] at hd; exact hd)) + 1) % (m - d) := by
  induction l with
  | nil => intro m d hd; simp [WitnessData.rotCodeAux] at hd
  | cons hd0 tl ih =>
    intro m d hd
    cases d with
    | zero => rfl
    | succ d =>
      have hd' : d < (WitnessData.rotCodeAux tl (m - 1)).length := by
        simpa [WitnessData.rotCodeAux] using hd
      simp only [WitnessData.rotCodeAux, List.getElem_cons_succ]
      rw [ih (m - 1) d hd', Nat.sub_sub, Nat.add_comm 1 d]

/-- One-step rotation of the code list is the list rotation. -/
theorem codeList_lehmerRotateCode {n : ℕ} (c : LehmerCode n) :
    codeList (lehmerRotateCode c) = WitnessData.rotCode n (codeList c) := by
  apply List.ext_getElem
  · simp [codeList, WitnessData.rotCode, rotCodeAux_length]
  · intro i hi1 hi2
    have hi1' : i < n := by simpa [codeList] using hi1
    have hrot := rotCodeAux_getElem (codeList c) n i hi2
    have hstep := lehmerRotateCode_pow_apply 1 c ⟨i, hi1'⟩
    rw [pow_one] at hstep
    change (codeList (lehmerRotateCode c))[i] = (WitnessData.rotCodeAux (codeList c) n)[i]
    rw [hrot]
    simp only [codeList, List.getElem_ofFn]
    exact hstep

/-- Iterated codes in the list orbit are the `List.range` images of code powers. -/
theorem orbitCodesAux_eq {n : ℕ} (c : LehmerCode n) :
    ∀ k : ℕ, WitnessData.orbitCodesAux n (codeList c) k =
      (List.range k).map (fun j => codeList ((lehmerRotateCode ^ j) c)) := by
  intro k
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [WitnessData.orbitCodesAux, ← codeList_lehmerRotateCode, ih,
      List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Equiv.Perm.one_apply]
    congr 1

/-- The list orbit of permutations is the image of the `lehmerRot` powers. -/
theorem orbitPerms_eq_map_pow {n : ℕ} (c : LehmerCode n) (k : ℕ) :
    WitnessData.orbitPerms n k (codeList c) =
      (List.range k).map (fun j => permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c))) := by
  change (WitnessData.orbitCodes n k (codeList c)).map (WitnessData.decode n) = _
  rw [WitnessData.orbitCodes, orbitCodesAux_eq, List.map_map]
  apply List.map_congr_left
  intro j _
  have hperm : permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)) =
      WitnessData.decode n (codeList ((lehmerRotateCode ^ j) c)) := by
    rw [← permList_decodePerm]
    congr 1
    have hconj : (lehmerRot ^ j) ((lehmerEquiv n).symm c) =
        (lehmerEquiv n).symm ((lehmerRotateCode ^ j) c) := by
      rw [lehmerRot_pow_conj j]
      simp [Equiv.trans_apply]
    rw [hconj]
    exact lehmerEquiv_symm_apply n ((lehmerRotateCode ^ j) c)
  exact hperm.symm

theorem listSum_range_eq_finsetSum (g : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map g).sum = ∑ j ∈ Finset.range k, g j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Fold of a scalar statistic over a list is the corresponding `ℕ` range sum. -/
theorem sumScalar_foldl_range {n : ℕ} (f : List ℕ → ℕ) (c : LehmerCode n) (k : ℕ) :
    WitnessData.sumScalarOverOrbit f (WitnessData.orbitPerms n k (codeList c)) =
      ∑ j ∈ Finset.range k, f (permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c))) := by
  rw [orbitPerms_eq_map_pow]
  have hgen : ∀ (l : List (List ℕ)) (acc : ℕ),
      l.foldl (fun a p => a + f p) acc = acc + (l.map f).sum := by
    intro l acc
    induction l generalizing acc with
    | nil => simp
    | cons p ps ih => simp [List.foldl_cons, ih, Nat.add_assoc]
  change (List.map _ (List.range k)).foldl _ 0 = _
  rw [hgen]
  simp [List.map_map, listSum_range_eq_finsetSum]

/-- Pointwise `getD` of a `zipAdd` fold is the range sum of pointwise counts. -/
theorem getD_sumOverOrbit {n : ℕ} (F : List ℕ → List ℕ) (c : LehmerCode n) (k idx : ℕ)
    (hlen : ∀ j ∈ Finset.range k,
      (F (permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)))).length = 6) :
    ((WitnessData.sumOverOrbit F (WitnessData.orbitPerms n k (codeList c))).getD idx 0) =
      ∑ j ∈ Finset.range k,
        (F (permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)))).getD idx 0 := by
  rw [orbitPerms_eq_map_pow]
  have hziplen : ∀ (a b : List ℕ), b.length = a.length →
      (WitnessData.zipAdd a b).length = a.length := by
    intro a
    induction a with
    | nil => intro b _; rfl
    | cons x xs ih =>
      intro b hb
      cases b with
      | nil => simp at hb
      | cons y ys => simp [WitnessData.zipAdd, ih ys (by simpa using hb)]
  have hzip : ∀ (a b : List ℕ) (i : ℕ), b.length = a.length →
      (WitnessData.zipAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
    intro a
    induction a with
    | nil =>
      intro b i hb
      cases b with
      | nil => simp [WitnessData.zipAdd]
      | cons _ _ => simp at hb
    | cons x xs ih =>
      intro b i hb
      cases b with
      | nil => simp at hb
      | cons y ys =>
        cases i with
        | zero => rfl
        | succ i => exact ih ys i (by simpa using hb)
  have hfold : ∀ (l : List (List ℕ)) (acc : List ℕ),
      acc.length = 6 → (∀ p ∈ l, (F p).length = 6) →
      (l.foldl (fun a p => WitnessData.zipAdd a (F p)) acc).getD idx 0 =
        acc.getD idx 0 + (l.map (fun p => (F p).getD idx 0)).sum := by
    intro l
    induction l with
    | nil => intro acc _ _; simp
    | cons p ps ih =>
      intro acc hacc hF
      have hp : (F p).length = 6 := hF p (by simp)
      have hacc6 : (WitnessData.zipAdd acc (F p)).length = 6 := by
        rw [hziplen acc (F p) (by omega), hacc]
      rw [List.foldl_cons, ih _ hacc6 (fun q hq => hF q (by simp [hq]))]
      rw [hzip acc (F p) idx (by omega)]
      simp [List.map_cons, List.sum_cons, add_assoc]
  change ((List.map (fun j => permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)))
      (List.range k)).foldl (fun a p => WitnessData.zipAdd a (F p))
      [0, 0, 0, 0, 0, 0]).getD idx 0 = _
  rw [hfold _ _ rfl (fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact hlen j (Finset.mem_range.mpr (List.mem_range.mp hj)))]
  have hzero : ([0, 0, 0, 0, 0, 0] : List ℕ).getD idx 0 = 0 := by
    rcases idx with _ | _ | _ | _ | _ | _ | _ <;> rfl
  rw [hzero, Nat.zero_add, List.map_map]
  exact listSum_range_eq_finsetSum
    (fun j => (F (permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)))).getD idx 0) k

/-- Generic `24`-vector version of the `zipAdd` fold bridge. -/
theorem getD_sumOverOrbit24 {n : ℕ} (F : List ℕ → List ℕ) (c : LehmerCode n) (k idx : ℕ)
    (hlen : ∀ j ∈ Finset.range k,
      (F (permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)))).length = 24) :
    ((WitnessData.sumOverOrbit24 F (WitnessData.orbitPerms n k (codeList c))).getD idx 0) =
      ∑ j ∈ Finset.range k,
        (F (permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)))).getD idx 0 := by
  rw [orbitPerms_eq_map_pow]
  have hziplen : ∀ (a b : List ℕ), b.length = a.length →
      (WitnessData.zipAdd a b).length = a.length := by
    intro a
    induction a with
    | nil => intro b _; rfl
    | cons x xs ih =>
      intro b hb
      cases b with
      | nil => simp at hb
      | cons y ys => simp [WitnessData.zipAdd, ih ys (by simpa using hb)]
  have hzip : ∀ (a b : List ℕ) (i : ℕ), b.length = a.length →
      (WitnessData.zipAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
    intro a
    induction a with
    | nil =>
      intro b i hb
      cases b with
      | nil => simp [WitnessData.zipAdd]
      | cons _ _ => simp at hb
    | cons x xs ih =>
      intro b i hb
      cases b with
      | nil => simp at hb
      | cons y ys =>
        cases i with
        | zero => rfl
        | succ i => exact ih ys i (by simpa using hb)
  have hfold : ∀ (l : List (List ℕ)) (acc : List ℕ),
      acc.length = 24 → (∀ p ∈ l, (F p).length = 24) →
      (l.foldl (fun a p => WitnessData.zipAdd a (F p)) acc).getD idx 0 =
        acc.getD idx 0 + (l.map (fun p => (F p).getD idx 0)).sum := by
    intro l
    induction l with
    | nil => intro acc _ _; simp
    | cons p ps ih =>
      intro acc hacc hF
      have hp : (F p).length = 24 := hF p (by simp)
      have hacc24 : (WitnessData.zipAdd acc (F p)).length = 24 := by
        rw [hziplen acc (F p) (by omega), hacc]
      rw [List.foldl_cons, ih _ hacc24 (fun q hq => hF q (by simp [hq]))]
      rw [hzip acc (F p) idx (by omega)]
      simp [List.map_cons, List.sum_cons, add_assoc]
  change (((List.range k).map (fun j => permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)))).foldl
      (fun a p => WitnessData.zipAdd a (F p)) (List.replicate 24 0)).getD idx 0 = _
  rw [hfold _ _ (by simp) (fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact hlen j (Finset.mem_range.mpr (List.mem_range.mp hj)))]
  have hzero : (List.replicate 24 0).getD idx 0 = 0 := by
    by_cases h : idx < 24
    · rw [list_getD_eq_getElem _ idx 0 (by simp [h]), List.getElem_replicate]
    · exact list_getD_eq_default _ idx 0 (by simp; omega)
  rw [hzero, Nat.zero_add, List.map_map]
  exact listSum_range_eq_finsetSum
    (fun j => (F (permList ((lehmerRot ^ j) ((lehmerEquiv n).symm c)))).getD idx 0) k

/-- The relative-order index of the `pat3 i` pattern is `i.1`. -/
theorem patIdx3_pat3 (i : Fin 6) : ∀ a b c : ℕ, List.Pairwise (· ≠ ·) [a, b, c] →
    (a < b ↔ (pat3 i) 0 < (pat3 i) 1) → (a < c ↔ (pat3 i) 0 < (pat3 i) 2) →
    (b < c ↔ (pat3 i) 1 < (pat3 i) 2) → WitnessData.patIdx3 a b c = i.1 := by
  intro a b c hdist h01 h02 h12
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hdist
  obtain ⟨⟨hab, hac⟩, hbc⟩ := hdist
  fin_cases i <;>
    (try rw [eq_true (by decide : (pat3 _) 0 < (pat3 _) 1), iff_true] at h01) <;>
    (try rw [eq_false (by decide : ¬ (pat3 _) 0 < (pat3 _) 1), iff_false] at h01) <;>
    (try rw [eq_true (by decide : (pat3 _) 0 < (pat3 _) 2), iff_true] at h02) <;>
    (try rw [eq_false (by decide : ¬ (pat3 _) 0 < (pat3 _) 2), iff_false] at h02) <;>
    (try rw [eq_true (by decide : (pat3 _) 1 < (pat3 _) 2), iff_true] at h12) <;>
    (try rw [eq_false (by decide : ¬ (pat3 _) 1 < (pat3 _) 2), iff_false] at h12) <;>
    simp only [WitnessData.patIdx3] <;> split_ifs <;> omega

/-- `bumpAt` preserves list length. -/
theorem bumpAt_length (v : List ℕ) (i : ℕ) :
    (WitnessData.bumpAt v i).length = v.length := by
  induction v generalizing i with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => simp [WitnessData.bumpAt, ih]

/-- `bumpAt` preserves length six. -/
theorem bumpAt_length6 (v : List ℕ) (hv : v.length = 6) (i : ℕ) :
    (WitnessData.bumpAt v i).length = 6 := by
  rw [bumpAt_length, hv]

/-- Occurrence count equals the corresponding filter cardinality over
increasing `Fin n` triples. -/
theorem occClassical_eq_filter_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin 6) :
    occClassical (pat3 i) σ =
      ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter (fun t =>
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        (σ t.1 < σ t.2.1 ↔ (pat3 i) 0 < (pat3 i) 1) ∧
        (σ t.1 < σ t.2.2 ↔ (pat3 i) 0 < (pat3 i) 2) ∧
        (σ t.2.1 < σ t.2.2 ↔ (pat3 i) 1 < (pat3 i) 2))).card := by
  unfold occClassical occGen
  apply Finset.card_bij (fun idx _ => (idx 0, idx 1, idx 2))
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen] at hidx ⊢
    exact ⟨hidx.1 (by decide), hidx.1 (by decide),
      hidx.2.2 0 1, hidx.2.2 0 2, hidx.2.2 1 2⟩
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    funext x
    fin_cases x
    · exact hab.1
    · exact hab.2.1
    · exact hab.2.2
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hlt01, hlt12, hc01, hc02, hc12⟩ := ht
    refine ⟨![t.1, t.2.1, t.2.2], ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOccGen]
    have hsymm : ∀ {u v : Fin n} {p q : Fin 3},
        u ≠ v → p ≠ q → (u < v ↔ p < q) → (v < u ↔ q < p) := by
      intro u v p q huv hpq h
      constructor <;> intro hlt
      · rcases lt_or_gt_of_ne hpq with h1 | h1
        · exact absurd (h.mpr h1) (not_lt.mpr (le_of_lt hlt))
        · exact h1
      · rcases lt_or_gt_of_ne huv with h1 | h1
        · exact absurd (h.mp h1) (not_lt.mpr (le_of_lt hlt))
        · exact h1
    have hne01 : σ t.1 ≠ σ t.2.1 := fun h => ne_of_lt hlt01 (σ.injective h)
    have hne02 : σ t.1 ≠ σ t.2.2 := fun h => ne_of_lt (lt_trans hlt01 hlt12) (σ.injective h)
    have hne12 : σ t.2.1 ≠ σ t.2.2 := fun h => ne_of_lt hlt12 (σ.injective h)
    have hp01 : (pat3 i) 0 ≠ (pat3 i) 1 := fun h => by have := (pat3 i).injective h; simp at this
    have hp02 : (pat3 i) 0 ≠ (pat3 i) 2 := fun h => by have := (pat3 i).injective h; simp at this
    have hp12 : (pat3 i) 1 ≠ (pat3 i) 2 := fun h => by have := (pat3 i).injective h; simp at this
    refine ⟨?_, (fun j hj => by cases hj), ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab
      · exact hlt01
      · exact lt_trans hlt01 hlt12
      · exact hlt12
    · intro a b
      fin_cases a <;> fin_cases b
      · simp
      · exact hc01
      · exact hc02
      · exact hsymm hne01 hp01 hc01
      · simp
      · exact hc12
      · exact hsymm hne02 hp02 hc02
      · exact hsymm hne12 hp12 hc12
      · simp

/-- The 24 permutations of `Fin 4` in lexicographic order matching
`WitnessData.patIdx4`: pattern `q` is the one-line permutation listed in
the task (0 is `0123`, 23 is `3210`), built from swaps. -/
def pat4 : Fin 24 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 2 3
  | ⟨2, _⟩ => Equiv.swap 1 2
  | ⟨3, _⟩ => Equiv.swap 1 3 * Equiv.swap 1 2
  | ⟨4, _⟩ => Equiv.swap 1 2 * Equiv.swap 1 3
  | ⟨5, _⟩ => Equiv.swap 1 3
  | ⟨6, _⟩ => Equiv.swap 0 1
  | ⟨7, _⟩ => Equiv.swap 0 1 * Equiv.swap 2 3
  | ⟨8, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 1
  | ⟨9, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1
  | ⟨10, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 1
  | ⟨11, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 1
  | ⟨12, _⟩ => Equiv.swap 0 1 * Equiv.swap 0 2
  | ⟨13, _⟩ => Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 0 2
  | ⟨14, _⟩ => Equiv.swap 0 2
  | ⟨15, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 2
  | ⟨16, _⟩ => Equiv.swap 0 2 * Equiv.swap 1 3
  | ⟨17, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2
  | ⟨18, _⟩ => Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3
  | ⟨19, _⟩ => Equiv.swap 0 1 * Equiv.swap 0 3
  | ⟨20, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 3
  | ⟨21, _⟩ => Equiv.swap 0 3
  | ⟨22, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 0 3
  | ⟨23, _⟩ => Equiv.swap 0 3 * Equiv.swap 1 2
  | ⟨_ + 24, h⟩ => absurd h (by omega)

theorem pat3_injective : Function.Injective pat3 := by
  have h : ∀ i j : Fin 6, (∀ x : Fin 3, pat3 i x = pat3 j x) → i = j := by decide
  intro i j hij
  exact h i j (fun x => congrFun (congrArg DFunLike.coe hij) x)

theorem pat3_surjective : Function.Surjective pat3 := by
  have hcard : Fintype.card (Fin 6) = Fintype.card (Equiv.Perm (Fin 3)) := by
    simp only [Fintype.card_perm, Fintype.card_fin]
    decide
  exact ((Fintype.bijective_iff_injective_and_card pat3).mpr ⟨pat3_injective, hcard⟩).2

theorem pat4_injective : Function.Injective pat4 := by
  have h : ∀ i j : Fin 24, (∀ x : Fin 4, pat4 i x = pat4 j x) → i = j := by decide
  intro i j hij
  exact h i j (fun x => congrFun (congrArg DFunLike.coe hij) x)

theorem pat4_surjective : Function.Surjective pat4 := by
  have hcard : Fintype.card (Fin 24) = Fintype.card (Equiv.Perm (Fin 4)) := by
    simp only [Fintype.card_perm, Fintype.card_fin]
    decide
  exact ((Fintype.bijective_iff_injective_and_card pat4).mpr ⟨pat4_injective, hcard⟩).2

/-- `getAt` on `permList` is the permutation value. -/
theorem getAt_permList {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < n) :
    WitnessData.getAt (permList σ) i = (σ ⟨i, hi⟩).1 := getD_permList σ i hi

/-- `patIdx3` of permutation values determines the pattern index when the
three positions are distinct and increasing. -/
theorem patIdx3_eq_of_pattern {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c)
    (i : Fin 6)
    (hpat : ∀ x y : Fin 3, σ (![a, b, c] x) < σ (![a, b, c] y) ↔ (pat3 i) x < (pat3 i) y) :
    WitnessData.patIdx3 (σ a).1 (σ b).1 (σ c).1 = i.1 := by
  have h01 : (σ a).1 < (σ b).1 ↔ (pat3 i) 0 < (pat3 i) 1 := hpat 0 1
  have h02 : (σ a).1 < (σ c).1 ↔ (pat3 i) 0 < (pat3 i) 2 := hpat 0 2
  have h12 : (σ b).1 < (σ c).1 ↔ (pat3 i) 1 < (pat3 i) 2 := hpat 1 2
  have hne01 : (σ a).1 ≠ (σ b).1 := fun h => ne_of_lt hab (σ.injective (Fin.ext h))
  have hne02 : (σ a).1 ≠ (σ c).1 := fun h => ne_of_lt (lt_trans hab hbc) (σ.injective (Fin.ext h))
  have hne12 : (σ b).1 ≠ (σ c).1 := fun h => ne_of_lt hbc (σ.injective (Fin.ext h))
  exact patIdx3_pat3 i (σ a).1 (σ b).1 (σ c).1
    (by simp [hne01, hne02, hne12]) h01 h02 h12

/-- Length of the six-vector produced by `countClassical3`. -/
theorem countClassical3_length (p : List ℕ) : (WitnessData.countClassical3 p).length = 6 := by
  have hgen : ∀ (l : List ℕ) (v : List ℕ), v.length = 6 →
      (l.foldl (fun v j => (List.range p.length).foldl (fun w k => if j < k then
        (List.range p.length).foldl (fun u l => if k < l then WitnessData.bump3 u
          (WitnessData.getAt p j) (WitnessData.getAt p k) (WitnessData.getAt p l)
          else u) w else w) v) v).length = 6 := by
    intro l v hv
    induction l generalizing v with
    | nil => exact hv
    | cons j js ih =>
      apply ih
      have h1 : ∀ (l2 : List ℕ) (v2 : List ℕ), v2.length = 6 →
          (l2.foldl (fun w k => if j < k then (List.range p.length).foldl (fun u l =>
            if k < l then WitnessData.bump3 u (WitnessData.getAt p j) (WitnessData.getAt p k)
              (WitnessData.getAt p l) else u) w else w) v2).length = 6 := by
        intro l2 v2 hv2
        induction l2 generalizing v2 with
        | nil => exact hv2
        | cons k ks ih2 =>
          apply ih2
          dsimp only
          by_cases hjk : j < k
          · simp only [hjk, ↓reduceIte]
            have h2 : ∀ (l3 : List ℕ) (v3 : List ℕ), v3.length = 6 →
                (l3.foldl (fun u l => if k < l then WitnessData.bump3 u
                  (WitnessData.getAt p j) (WitnessData.getAt p k)
                  (WitnessData.getAt p l) else u) v3).length = 6 := by
              intro l3 v3 hv3
              induction l3 generalizing v3 with
              | nil => exact hv3
              | cons l ls ih3 =>
                apply ih3
                dsimp only
                by_cases hkl : k < l
                · simp only [hkl, ↓reduceIte]; exact bumpAt_length6 _ hv3 _
                · simp only [hkl, ↓reduceIte]; exact hv3
            exact h2 _ _ hv2
          · simp only [hjk, ↓reduceIte]; exact hv2
      exact h1 _ _ hv
  exact hgen _ _ rfl

/-- Pointwise behaviour of `bumpAt` at the bumped index. -/
theorem bumpAt_getD_self (v : List ℕ) (i : ℕ) (hi : i < v.length) :
    (WitnessData.bumpAt v i).getD i 0 = v.getD i 0 + 1 := by
  induction v generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      exact ih i hi'

/-- `bumpAt` does not change entries other than the bump index. -/
theorem bumpAt_getD_ne (v : List ℕ) : ∀ (bump : ℕ) (i : ℕ),
    i ≠ bump → (WitnessData.bumpAt v bump).getD i 0 = v.getD i 0 := by
  intro bump i hi
  induction v generalizing bump i with
  | nil => rfl
  | cons x xs ih =>
    cases bump with
    | zero =>
      cases i with
      | zero => exact absurd rfl hi
      | succ i => rfl
    | succ bump =>
      cases i with
      | zero => rfl
      | succ i =>
        have hne : i ≠ bump := by omega
        exact ih bump i hne

end LehmerHomomesy
