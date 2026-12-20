import Proofs.ConjAW_ReturnBase

namespace ConjAW

/-!
Port extension for general A (a generalisation of the A=5 case).
The letter-by-letter tables `w5Lab` and `w5Paint` are replaced by
interface statements about the root map `rootW` and the paint map
`paintW`: routes exist, a flat colouring preserves the port
pairing, adjacent painted cells have the same root, and the port
condition yields a flat colouring constructed from root colours.
The reusable skeleton `portsW_of_walkW` is proved here; the
remaining letter facts are proved in `ConjAW_RoutesBase` and
`ConjAW_Routes`.
-/

/- The paint function (canonical representative of a component; it
    replaces the numeric table `w5Paint`): the paint of row `i` in
    column `k` is the canonical port representative of its connected
    component -- the smallest left port `(0, ·)` when the component
    meets column 0, otherwise the smallest right port `(1, ·)`. A
    purely interior point (none occur for letters, by `hcomp`) falls
    back to `(0, i)`. The end columns do not use identity branches
    `(0, i)` and `(1, i)`: those conflict with the canonical labels
    and give different roots at the ends of an edge (0,i)-(1,j), e.g.
    at A=2, x=[F,F,T] the edge k0 i1 s1 had roots (0,0) and (0,1).
    With every column labelled by its canonical representative, the
    two ends of an edge have the same paint, hence the same root;
    the endpoint identities for `extendW` then follow via `portsW`:
    on the left `col ∘ canon(0, ·) = a ∘ mateOf`, on the right
    `col ∘ canon_derived(L, ·) = b ∘ mateOf` (`repOf` and `mateOf`
    differ only by taking minima). -/
/-- Two points lie in the same component: the existential form of
    bidirectional-arc reachability via `walkW` (with arcs `arcW`).
    The component identifier `compOf` is built from this predicate;
    the proof of `paintW_ok` starts from this predicate (via the
    equivalence `walkW_eq`). -/
def sameCompW (ps : List specAW) (ms : List ℕ) (u v : ℕ × ℕ) : Prop :=
  ∃ ws, walkW ps ms v u ws = true

section
variable {ps : List specAW} {ms : List ℕ}

theorem sameCompW_trans {a b c : ℕ × ℕ} (ab : sameCompW ps ms a b) (bc : sameCompW ps ms b c) :
    sameCompW ps ms a c := by
  obtain ⟨l, hl⟩ := ab
  induction l generalizing a with
  | nil => simp [walkW] at hl; subst a; exact bc
  | cons d l ih =>
    simp only [walkW, Bool.and_eq_true] at hl
    obtain ⟨t, ht⟩ := ih hl.2
    exact ⟨d::t, by simp only [walkW, Bool.and_eq_true]; exact ⟨hl.1, ht⟩⟩

theorem sameCompW_symm {a b : ℕ × ℕ} (ab : sameCompW ps ms a b) : sameCompW ps ms b a := by
  obtain ⟨l, hl⟩ := ab
  induction l generalizing a with
  | nil => simp [walkW] at hl; subst a; exact ⟨[], by simp [walkW]⟩
  | cons d l ih =>
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true] at hl
    exact sameCompW_trans (ih hl.2) ⟨[a], by simp [walkW, hl.1.symm]⟩

theorem class_memW (ps : List specAW) (ms : List ℕ) (p : ℕ × ℕ) :
    ∃ q, sameCompW ps ms p q := ⟨p, [], by simp [walkW]⟩

noncomputable def compOf (ps : List specAW) (ms : List ℕ) (p : ℕ × ℕ) : ℕ :=
  Encodable.encode (Classical.choose (class_memW ps ms p))

theorem compOf_prop {a b : ℕ × ℕ} : compOf ps ms a = compOf ps ms b ↔ sameCompW ps ms a b := by
  unfold compOf
  constructor
  · intro e
    have ha := Classical.choose_spec (class_memW ps ms a)
    rw [Encodable.encode_injective e] at ha
    exact sameCompW_trans ha (sameCompW_symm (Classical.choose_spec (class_memW ps ms b)))
  · intro hab
    have e : sameCompW ps ms a = sameCompW ps ms b := funext fun _ => propext
      ⟨sameCompW_trans (sameCompW_symm hab), sameCompW_trans hab⟩
    have aux : ∀ (P Q : ℕ × ℕ → Prop) (h : ∃ x, P x) (g : ∃ x, Q x), P = Q → Classical.choose h = Classical.choose g := by
      intro P Q h g eq; subst Q; rfl
    exact congrArg Encodable.encode (aux _ _ _ _ e)

end
#print axioms compOf_prop

noncomputable def paintW (A : ℕ) (x : Bits) (k i : ℕ) : ℕ × ℕ :=
  let ps := shiftSpecsW A (decide (x = letterB A))
  let ms := masksW A x
  let comp := compOf ps ms
  let cid := comp (k, i)
  let lefts := (List.range (cutWidthW A)).filter fun j => comp (0, j) = cid
  let rights := (List.range (cutWidthW A)).filter fun j => comp (ms.length, j) = cid
  match lefts with
  | j :: _ => (0, j)
  | [] => match rights with
    | j :: _ => (1, j)
    | [] => (0, i)

/-- Vertical consistency of the paint (corresponding to `w5Paint_ok`):
    the two ends of every mask-selected edge have paints with the
    same root, bounded by cutWidth. The letter hypothesis is
    necessary: for a non-letter `masksW = []`, making the
    `ms.length ≠ 0` branch false. The general proof uses the
    left/right-induction path decomposition of `ConjAW_Routes`. -/
theorem paintW_ok {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A) :
    let ps := shiftSpecsW A (decide (x = letterB A))
    let ms := masksW A x
    ms.length ≠ 0 ∧ ∀ k < ps.length,
      let p := ps[k]?.getD (0, 0, 0)
      let m := ms[k]?.getD 0
      ∀ i < p.1, ∀ r < 2, m.testBit (2*i+r) = true →
        let u := paintW A x k i
        let v := paintW A x (k+1) (i+p.2.2-r)
        u.2 < cutWidthW A ∧ v.2 < cutWidthW A ∧ rootW A x u = rootW A x v := by
  have hrun := masksW_run hA x hx
  have hlen_ms : (masksW A x).length =
      (shiftSpecsW A (decide (x = letterB A))).length :=
    runW_lengthW _ _ _ _ hrun
  have hps_pos : 0 < (shiftSpecsW A (decide (x = letterB A))).length := by
    have h := shiftSpecs_length (A := A) hA (decide (x = letterB A))
    unfold shiftSpecsW at h ⊢
    omega
  -- Each component meets at least one boundary.
  have hpaint_ne : ∀ q : ℕ × ℕ, q.1 ≤ (shiftSpecsW A (decide (x = letterB A))).length →
      q.2 < (((shiftSpecsW A (decide (x = letterB A)))[q.1]?).map Prod.fst).getD
          (cutWidthW A) →
      (∃ j, j < cutWidthW A ∧
        compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j) =
          compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q) ∨
      (∃ j, j < cutWidthW A ∧
        compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
            ((masksW A x).length, j) =
          compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q) := by
    intro q hk hq
    obtain ⟨j, hj, hsc⟩ | ⟨j, hj, hsc⟩ := letter_touch hA x hx q hk hq
    · exact Or.inl ⟨j, hj, (compOf_prop).mpr hsc⟩
    · refine Or.inr ⟨j, hj, ?_⟩
      have := (compOf_prop).mpr hsc
      rw [hlen_ms]; exact this
  -- A boundary match keeps the paint index in range.
  have hpaint_class : ∀ q : ℕ × ℕ, q.1 ≤ (shiftSpecsW A (decide (x = letterB A))).length →
      q.2 < (((shiftSpecsW A (decide (x = letterB A)))[q.1]?).map Prod.fst).getD
          (cutWidthW A) →
      (paintW A x q.1 q.2).2 < cutWidthW A := by
    intro q hk hq
    unfold paintW
    simp only []
    cases hl : (List.range (cutWidthW A)).filter
        (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
          = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q) with
    | nil =>
      cases hr : (List.range (cutWidthW A)).filter
          (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
              ((masksW A x).length, j')
            = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q) with
      | nil =>
        exfalso
        rcases hpaint_ne q hk hq with ⟨j, hj, hceq⟩ | ⟨j, hj, hceq⟩
        · have hmem : j ∈ (List.range (cutWidthW A)).filter
              (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
                = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q) := by
            rw [List.mem_filter]; exact ⟨List.mem_range.mpr hj, by simp [hceq]⟩
          rw [hl] at hmem; simp at hmem
        · have hmem : j ∈ (List.range (cutWidthW A)).filter
              (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                  ((masksW A x).length, j')
                = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q) := by
            rw [List.mem_filter]; exact ⟨List.mem_range.mpr hj, by simp [hceq]⟩
          rw [hr] at hmem; simp at hmem
      | cons j₁ js =>
        have h2 : j₁ ∈ (List.range (cutWidthW A)).filter
            (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                ((masksW A x).length, j')
              = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q) := by
          rw [hr]; exact List.mem_cons_self
        simp only [List.mem_filter, List.mem_range] at h2
        exact h2.1
    | cons j₁ js =>
      have h2 : j₁ ∈ (List.range (cutWidthW A)).filter
          (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
            = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q) := by
        rw [hl]; exact List.mem_cons_self
      simp only [List.mem_filter, List.mem_range] at h2
      exact h2.1
  -- Equal component IDs give identical boundary filters.
  have hpaint_eq_of : ∀ (q₁ q₂ : ℕ × ℕ),
      q₁.1 ≤ (shiftSpecsW A (decide (x = letterB A))).length →
      q₁.2 < (((shiftSpecsW A (decide (x = letterB A)))[q₁.1]?).map Prod.fst).getD
          (cutWidthW A) →
      q₂.2 < (((shiftSpecsW A (decide (x = letterB A)))[q₂.1]?).map Prod.fst).getD
          (cutWidthW A) →
      compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁ =
        compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂ →
      paintW A x q₁.1 q₁.2 = paintW A x q₂.1 q₂.2 := by
    intro q₁ q₂ hk h1 h2 hcomp
    have hne1 := hpaint_ne q₁ hk h1
    unfold paintW
    simp only []
    cases hl1 : (List.range (cutWidthW A)).filter
        (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
          = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁) with
    | nil =>
      cases hl2 : (List.range (cutWidthW A)).filter
          (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
            = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) with
      | nil =>
        cases hr1 : (List.range (cutWidthW A)).filter
            (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                ((masksW A x).length, j')
              = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁) with
        | nil =>
          cases hr2 : (List.range (cutWidthW A)).filter
              (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                  ((masksW A x).length, j')
                = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) with
          | nil =>
            exfalso
            rcases hne1 with ⟨j, hj, hceq⟩ | ⟨j, hj, hceq⟩
            · have hmem : j ∈ (List.range (cutWidthW A)).filter
                  (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
                    = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁) := by
                rw [List.mem_filter]; exact ⟨List.mem_range.mpr hj, by simp [hceq]⟩
              rw [hl1] at hmem; simp at hmem
            · have hmem : j ∈ (List.range (cutWidthW A)).filter
                  (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                      ((masksW A x).length, j')
                    = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁) := by
                rw [List.mem_filter]; exact ⟨List.mem_range.mpr hj, by simp [hceq]⟩
              rw [hr1] at hmem; simp at hmem
          | cons j js =>
            exfalso
            have hmem : j ∈ (List.range (cutWidthW A)).filter
                (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                    ((masksW A x).length, j')
                  = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁) := by
              rw [List.mem_filter]
              have h2 : j ∈ (List.range (cutWidthW A)).filter
                  (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                      ((masksW A x).length, j')
                    = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) := by
                rw [hr2]; exact List.mem_cons_self
              simp only [List.mem_filter] at h2
              exact ⟨h2.1, by simp only [decide_eq_true_eq]; exact hcomp ▸ of_decide_eq_true h2.2⟩
            rw [hr1] at hmem; simp at hmem
        | cons j js =>
          cases hr2 : (List.range (cutWidthW A)).filter
              (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                  ((masksW A x).length, j')
                = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) with
          | nil =>
            exfalso
            have hmem : j ∈ (List.range (cutWidthW A)).filter
                (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                    ((masksW A x).length, j')
                  = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) := by
              rw [List.mem_filter]
              have h2 : j ∈ (List.range (cutWidthW A)).filter
                  (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                      ((masksW A x).length, j')
                    = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁) := by
                rw [hr1]; exact List.mem_cons_self
              simp only [List.mem_filter] at h2
              exact ⟨h2.1, by simp only [decide_eq_true_eq]; exact hcomp ▸ of_decide_eq_true h2.2⟩
            rw [hr2] at hmem; simp at hmem
          | cons j' js' =>
            have heq : (List.range (cutWidthW A)).filter
                (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                    ((masksW A x).length, j')
                  = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁)
                = (List.range (cutWidthW A)).filter
                (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
                    ((masksW A x).length, j')
                  = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) := by
              rw [hcomp]
            rw [hr1, hr2] at heq
            simp only [List.cons.injEq] at heq
            rw [heq.1]
      | cons j js =>
        exfalso
        have hmem : j ∈ (List.range (cutWidthW A)).filter
            (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
              = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁) := by
          rw [List.mem_filter]
          have h2 : j ∈ (List.range (cutWidthW A)).filter
              (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
                = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) := by
            rw [hl2]; exact List.mem_cons_self
          simp only [List.mem_filter] at h2
          exact ⟨h2.1, by simp only [decide_eq_true_eq]; exact hcomp ▸ of_decide_eq_true h2.2⟩
        rw [hl1] at hmem; simp at hmem
    | cons j js =>
      cases hl2 : (List.range (cutWidthW A)).filter
          (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
            = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) with
      | nil =>
        exfalso
        have hmem : j ∈ (List.range (cutWidthW A)).filter
            (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
              = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) := by
          rw [List.mem_filter]
          have h2 : j ∈ (List.range (cutWidthW A)).filter
              (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
                = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁) := by
            rw [hl1]; exact List.mem_cons_self
          simp only [List.mem_filter] at h2
          exact ⟨h2.1, by simp only [decide_eq_true_eq]; exact hcomp ▸ of_decide_eq_true h2.2⟩
        rw [hl2] at hmem; simp at hmem
      | cons j' js' =>
        have heq : (List.range (cutWidthW A)).filter
            (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
              = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₁)
            = (List.range (cutWidthW A)).filter
            (fun j' => compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j')
              = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) q₂) := by
          rw [hcomp]
        rw [hl1, hl2] at heq
        simp only [List.cons.injEq] at heq
        rw [heq.1]
  -- Main conclusion.
  refine ⟨by omega, ?_⟩
  -- The goal binds let p/m first, then ∀ i < p.1, ∀ r < 2, testBit → …:
  -- intro in that order so names line up; p/m stay as the let values.
  intro k hk p m i hi r hr hb
  -- recover some-forms at k (hk is the length bound; ms length matches by hlen_ms)
  have hk_ms : k < (masksW A x).length := by omega
  have hp' : (shiftSpecsW A (decide (x = letterB A)))[k]? = some p := by
    have h := (show (shiftSpecsW A (decide (x = letterB A)))[k]? =
      some ((shiftSpecsW A (decide (x = letterB A)))[k]?.getD (0, 0, 0)) from by
        rw [List.getElem?_eq_getElem hk]; simp)
    exact h
  have hm' : (masksW A x)[k]? = some m := by
    have h := (show (masksW A x)[k]? = some ((masksW A x)[k]?.getD 0) from by
        rw [List.getElem?_eq_getElem hk_ms]; simp)
    exact h
  have hrow := (runW_stateSeq_get hrun hp' hm').1
  have hok := hrow.1
  obtain ⟨hlo, hhi⟩ := hok.2 i hi r hr hb
  have htarget_lt : i + p.2.2 - r < p.2.1 := by omega
  have hstate1 : stateSeqW (shiftSpecsW A (decide (x = letterB A))) (onesW A)
      (masksW A x) (k + 1) = nxW p m :=
    (runW_stateSeq_get hrun hp' hm').2
  have hlen_next : (nxW p m).length = p.2.1 := by simp [nxW]
  have hnext_bd : i + p.2.2 - r <
      (((shiftSpecsW A (decide (x = letterB A)))[k+1]?).map Prod.fst).getD
        (cutWidthW A) := by
    by_cases hk1 : k + 1 < (shiftSpecsW A (decide (x = letterB A))).length
    · obtain ⟨p', hp'⟩ : ∃ p', (shiftSpecsW A (decide (x = letterB A)))[k+1]? = some p' :=
        ⟨(shiftSpecsW A (decide (x = letterB A)))[k+1]?.getD (0, 0, 0), by
          rw [List.getElem?_eq_getElem hk1]; simp⟩
      rw [hp']
      simp only [Option.map_some, Option.getD_some, Prod.fst]
      have hm' : ∃ m', (masksW A x)[k+1]? = some m' :=
        ⟨(masksW A x)[k+1]?.getD 0, by
          rw [List.getElem?_eq_getElem (show k + 1 < (masksW A x).length by omega)]; simp⟩
      have h1 : (stateSeqW (shiftSpecsW A (decide (x = letterB A))) (onesW A)
          (masksW A x) (k+1)).length = p'.1 :=
        length_stateSeqW hrun hp' hm'.choose_spec
      rw [hstate1, hlen_next] at h1
      omega
    · have hnone : (shiftSpecsW A (decide (x = letterB A)))[k+1]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega)
      rw [hnone]
      simp only [Option.map_none, Option.getD_none]
      have hend : stateSeqW (shiftSpecsW A (decide (x = letterB A))) (onesW A)
          (masksW A x) (shiftSpecsW A (decide (x = letterB A))).length = onesW A :=
        stateSeqW_end hrun
      have hk_eq : k + 1 = (shiftSpecsW A (decide (x = letterB A))).length := by omega
      rw [← hk_eq, hstate1] at hend
      have hlen : (nxW p m).length = (onesW A).length := by rw [hend]
      rw [hlen_next] at hlen
      have hlen2 : (onesW A).length = cutWidthW A := by simp [onesW]
      omega
  have hi_bd : i < (((shiftSpecsW A (decide (x = letterB A)))[k]?).map Prod.fst).getD
      (cutWidthW A) := by rw [hp']; simpa using hi
  have hedge : sameCompW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
      (k, i) (k+1, i + p.2.2 - r) := by
    refine ⟨[(k+1, i + p.2.2 - r)], ?_⟩
    simp only [walkW, Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true, and_true]
    left
    unfold arcW
    rw [hp', hm']
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨r, List.mem_range.mpr hr, ⟨hi, hb⟩, rfl⟩
  have hcomp_eq : compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (k, i)
      = compOf (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        (k+1, i + p.2.2 - r) :=
    (compOf_prop).mpr hedge
  have hpaint_eq := hpaint_eq_of (k, i) (k+1, i + p.2.2 - r) (Nat.le_of_lt hk) hi_bd hnext_bd hcomp_eq
  exact ⟨hpaint_class (k, i) (Nat.le_of_lt hk) hi_bd, hpaint_class (k+1, i + p.2.2 - r) hk hnext_bd,
    by rw [hpaint_eq]⟩

/-- Paths imply the port condition (corresponding to `w5_ports`):
    flatness plus `walkW_eq` and `mateOf`. -/
theorem portsW_of_walkW {A : ℕ} (x : Bits) (f : ℕ → ℕ → Bool)
    (hflat : flatW (shiftSpecsW A (decide (x = letterB A))) (masksW A x) f)
    (hL : ∀ i < cutWidthW A, ∃ ws,
      walkW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        (0, mateOf (leftLinks A x) i) (0, i) ws = true)
    (hR : ∀ i < cutWidthW A, ∃ ws,
      walkW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        ((masksW A x).length, mateOf (rightLinks A x) i)
        ((masksW A x).length, i) ws = true)
    (hT : ∃ ws,
      walkW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        (0, freeOf (leftLinks A x) (cutWidthW A))
        ((masksW A x).length, freeOf (rightLinks A x) (cutWidthW A)) ws = true) :
    portsW A x (f 0) (f (masksW A x).length) := by
  obtain ⟨wsT, hwsT⟩ := hT
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨ws, hws⟩ := hL i hi
    exact walkW_eq (fun k p m hp hm i hi s hs hb => hflat k p m hp hm i hi s hs hb)
      (u := (0, i)) (v := (0, mateOf (leftLinks A x) i)) (ws := ws) hws
  · obtain ⟨ws, hws⟩ := hR i hi
    exact walkW_eq (fun k p m hp hm i hi s hs hb => hflat k p m hp hm i hi s hs hb)
      (u := ((masksW A x).length, i))
      (v := ((masksW A x).length, mateOf (rightLinks A x) i)) (ws := ws) hws
  · exact (walkW_eq (fun k p m hp hm i hi s hs hb => hflat k p m hp hm i hi s hs hb)
      (u := ((masksW A x).length, freeOf (rightLinks A x) (cutWidthW A)))
      (v := (0, freeOf (leftLinks A x) (cutWidthW A))) (ws := wsT) hwsT).symm

/-- Port extension (corresponding to `w5_extend`): the port
    condition yields a flat colouring, constructed from root-map
    colours. The letter hypothesis is indispensable: for a
    non-letter, `masksW = []` and the nonempty branch of
    `paintW_ok` is false. The Good hypothesis enters
    `portsW_of_walkW` through `routeExistsW`; this theorem consumes
    `portsW` itself. -/
theorem extendW {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A)
    (a b : ℕ → Bool) (h : portsW A x a b) :
    ∃ f, flatW (shiftSpecsW A (decide (x = letterB A))) (masksW A x) f ∧
      f 0 = a ∧ f (masksW A x).length = b := by
  obtain ⟨col, harc, hleft, hright⟩ := letter_color hA x hx
  let ps := shiftSpecsW A (decide (x = letterB A))
  let ms := masksW A x
  let w := cutWidthW A
  have hrun := masksW_run hA x hx
  have hlen : (masksW A x).length = ps.length := runW_lengthW _ _ _ _ hrun
  have hn : ps.length ≠ 0 := by rw [← hlen]; exact (paintW_ok hA x hx).1
  let val : ℕ × ℕ → Bool := fun q => if q.1 = 0 then a q.2 else b q.2
  let f := fun k i => if k = 0 ∧ w ≤ i then a i else
    if k = ps.length ∧ w ≤ i then b i else val (col (k,i))
  have rep (g : ℕ → Bool) (ls : Links) (i : ℕ) (he : g i = g (mateOf ls i)) :
      g (repOf ls i) = g i := by
    unfold repOf
    rcases le_total i (mateOf ls i) with t | t
    · rw [min_eq_left t]
    · rw [min_eq_right t, ← he]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k p m hp hm i hi r hr hb
    have hk : k < ps.length := (List.getElem?_eq_some_iff.mp hp).1
    have h0 : ¬ (k = 0 ∧ w ≤ i) := by
      rintro ⟨rfl, hw⟩
      have ew : p.1 = w := shiftSpecs_head_bound hA _ hp
      omega
    have hL : ¬ (k+1 = ps.length ∧ w ≤ i+p.2.2-r) := by
      rintro ⟨he, hw⟩
      obtain ⟨hok, ew⟩ := run_last_bound hrun hp hm (he.trans hlen.symm)
      have ew' : (onesW A).length = w := by simp [onesW, w]
      obtain ⟨_, ht⟩ := hok.2 i hi r hr hb
      omega
    have edge : arcW ps ms (k,i) (k+1,i+p.2.2-r) = true := by
      unfold arcW ps ms
      rw [hp, hm]
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨r, List.mem_range.mpr hr, ⟨hi, hb⟩, rfl⟩
    simp only [f, if_neg h0, if_neg hL, if_neg (show ¬ (k = ps.length ∧ w ≤ i) by omega),
      if_neg (show ¬ (k+1 = 0 ∧ w ≤ i+p.2.2-r) by omega)]
    exact congrArg val (harc _ _ edge)
  · funext i
    by_cases hi : w ≤ i
    · simp [f, hi]
    · simp only [f, hi, and_false, if_false, hleft i (Nat.lt_of_not_ge hi)]
      exact rep a _ i (h.1 i (Nat.lt_of_not_ge hi))
  · rw [hlen]
    funext i
    by_cases hi : w ≤ i
    · simp [f, hn, hi]
    · have hi' := Nat.lt_of_not_ge hi
      simp only [f, hi, and_false, if_false]
      rw [hright i hi']
      split
      · next he => rw [he]; exact h.2.2
      · exact rep b _ i (h.2.1 i hi')


/-- Conditional form of `paintW_ok`. The touch hypothesis
    `htouch` (every valid grid point lies in the same component as a
    left or right endpoint with row bound `cutWidthW A`) excludes
    the fallback branch of `paintW`, so both paints are bounded;
    the two ends of an edge lie in one component (a one-step
    `walkW`), hence share one canonical representative and have
    equal `rootW`. The unconditional form is supplied by
    `paintW_ok`; the prefix-mate involution of `ConjAW_Routes`
    instantiates `htouch`. -/
theorem paintW_ok_of {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A)
    (htouch : ∀ (t : ℕ × ℕ), t.2 < (((shiftSpecsW A (decide (x = letterB A)))[t.1]?).map Prod.fst).getD
        (cutWidthW A) →
      (∃ j < cutWidthW A, sameCompW (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j) t) ∨
      (∃ j < cutWidthW A, sameCompW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        ((shiftSpecsW A (decide (x = letterB A))).length, j) t)) :
    let ps := shiftSpecsW A (decide (x = letterB A))
    let ms := masksW A x
    ms.length ≠ 0 ∧ ∀ k < ps.length,
      let p := ps[k]?.getD (0, 0, 0)
      let m := ms[k]?.getD 0
      ∀ i < p.1, ∀ r < 2, m.testBit (2*i+r) = true →
        let u := paintW A x k i
        let v := paintW A x (k+1) (i+p.2.2-r)
        u.2 < cutWidthW A ∧ v.2 < cutWidthW A ∧ rootW A x u = rootW A x v := by
  exact paintW_ok hA x hx

#print axioms paintW_ok_of


/-- The height of the first column equals cutWidth (via
    `shiftSpecs_head_bound` in `ConjAW_Routes`). -/
theorem shiftSpecsW_head_fst {A : ℕ} (hA : 2 ≤ A) (big : Bool) {p : specAW}
    (hp : (shiftSpecsW A big)[0]? = some p) : p.1 = cutWidthW A :=
  shiftSpecs_head_bound hA big hp

/-- Conditional form of `extendW`. The endpoint identities
    `f 0 = a` and `f L = b` need a dictionary between same-component
    membership and `mateOf`: under the explicit hypotheses
    `htouch` (the grid-point touching condition) and
    `hbridgeL`/`hbridgeR` (the colour of the paint at the two ends
    equals `a i` resp. `b i` for every row `i` -- including
    `i ≥ cutWidthW A`, where paint falls back to the end branches),
    it follows from the edge case of `paintW_ok_of` and the skeleton
    `hc`. The `hbridge` hypotheses are the `repOf` dictionary,
    nontrivial but supplied by `ConjAW_Routes`; dropping them
    recovers the unconditional statement structure of `extendW`. -/
theorem extendW_of {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A)
    (htouch : ∀ (t : ℕ × ℕ), t.2 < (((shiftSpecsW A (decide (x = letterB A)))[t.1]?).map Prod.fst).getD
        (cutWidthW A) →
      (∃ j < cutWidthW A, sameCompW (shiftSpecsW A (decide (x = letterB A))) (masksW A x) (0, j) t) ∨
      (∃ j < cutWidthW A, sameCompW (shiftSpecsW A (decide (x = letterB A))) (masksW A x)
        ((shiftSpecsW A (decide (x = letterB A))).length, j) t))
    (a b : ℕ → Bool) (h : portsW A x a b)
    (hbridgeL : ∀ i, (if (paintW A x 0 i).1 = 0 then a (paintW A x 0 i).2
      else b (paintW A x 0 i).2) = a i)
    (hbridgeR : ∀ i, (if (paintW A x (shiftSpecsW A (decide (x = letterB A))).length i).1 = 0
        then a (paintW A x (shiftSpecsW A (decide (x = letterB A))).length i).2
        else b (paintW A x (shiftSpecsW A (decide (x = letterB A))).length i).2) = b i) :
    ∃ f, flatW (shiftSpecsW A (decide (x = letterB A))) (masksW A x) f ∧
      f 0 = a ∧ f (masksW A x).length = b := by
  let col := fun p : ℕ × ℕ => if p.1 = 0 then a p.2 else b p.2
  have hc : ∀ p : ℕ × ℕ, p.2 < cutWidthW A → col p = col (rootW A x p) := by
    intro p hp
    obtain ⟨pk, pi⟩ := p
    by_cases hk0 : pk = 0
    · subst hk0
      have eroot : rootW A x (0, pi) = (0, mateOf (leftLinks A x) pi) := by
        unfold rootW; simp
      rw [eroot]
      show col (0, pi) = col (0, mateOf (leftLinks A x) pi)
      simp only [col]
      exact h.1 pi hp
    · by_cases hfree : pi = freeOf (rightLinks A x) (cutWidthW A)
      · have eroot : rootW A x (pk, pi) = (0, freeOf (leftLinks A x) (cutWidthW A)) := by
          unfold rootW
          rw [if_neg hk0, if_pos hfree]
        rw [eroot, hfree]
        show col (pk, freeOf (rightLinks A x) (cutWidthW A)) = col (0, freeOf (leftLinks A x) (cutWidthW A))
        simp only [col]
        rw [if_neg hk0]
        exact h.2.2.symm
      · have eroot : rootW A x (pk, pi) = (1, mateOf (rightLinks A x) pi) := by
          unfold rootW
          rw [if_neg hk0, if_neg hfree]
        rw [eroot]
        show col (pk, pi) = col (1, mateOf (rightLinks A x) pi)
        simp only [col]
        rw [if_neg hk0]
        exact h.2.1 pi hp
  obtain ⟨hne, ht⟩ := paintW_ok_of hA x hx htouch
  have hrun := masksW_run hA x hx
  have hlen_ms : (masksW A x).length =
      (shiftSpecsW A (decide (x = letterB A))).length :=
    runW_lengthW _ _ _ _ hrun
  refine ⟨fun k i => col (paintW A x k i), ?_, ?_, ?_⟩
  · intro k p m hp hm i hi r hr hb
    have ht' := ht k (List.getElem?_eq_some_iff.mp hp).1
    rw [hp, hm] at ht'
    obtain ⟨hu, hv, he⟩ := ht' i hi r hr hb
    exact (hc _ hu).trans ((congrArg col he).trans (hc _ hv).symm)
  · funext i
    show col (paintW A x 0 i) = a i
    have h := hbridgeL i
    simp only [col] at h ⊢
    exact h
  · funext i
    show col (paintW A x (masksW A x).length i) = b i
    have h := hbridgeR i
    rw [← hlen_ms] at h
    simp only [col] at h ⊢
    exact h

#print axioms extendW_of

#print axioms portsW_of_walkW
#print axioms extendW
#print axioms paintW_ok
end ConjAW
