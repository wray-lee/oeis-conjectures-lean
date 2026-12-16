import Proofs.Leaper_DiagThresh
import Proofs.Leaper_ListCycle
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# Upper bound for `muDiv a (a+1)`: value segments at `n = a*(2a+1)+1`

Explicit Hamiltonian cycle (paper construction, proof-U Sec. 2):
`Head ++ A_0 .. A_{Q-1} ++ Corner ++ D_{Q-1} .. D_0`, `Q = a/2`,
vertex values `v = a*u + r` with `0 <= r < a`. This module holds the value
segment definitions, their membership characterisations, disjointness
(nodup) and length, plus the bound-generalised `pmap` transfer lemmas
copied from `Leaper_DiagThresh` with `6a+3` replaced by a general `n`.
The chain lemmas and the main theorems live in `Proofs.MuDiv_Upper`.
-/

namespace Leaper

/-- Head segment: `(0,0)`, then `(1,r),(0,r)` for `r = 1..a-1`. -/
def headSegU (a : ℕ) : List ℕ :=
  [a * 0 + 0] ++ (List.range (a - 1)).flatMap
    (fun k => [a * 1 + (k + 1), a * 0 + (k + 1)])

/-- Ascending segment `A_m`, `c = 4m+2`, `t = 2m+1`: `(c,0),(c+1,0)`; pairs
`(c+2,r),(c+1,r)` for `r = 1..t`; if `t+1 <= a-1` the single `(c+2,t+1)` then
pairs `(c+3,r),(c+2,r)` for `r = t+2..a-1`. -/
def aSegU (a m : ℕ) : List ℕ :=
  [a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] ++
    (List.range (2 * m + 1)).flatMap
      (fun k => [a * (4 * m + 4) + (k + 1), a * (4 * m + 3) + (k + 1)]) ++
    (if 2 * m + 1 + 1 ≤ a - 1 then [a * (4 * m + 4) + (2 * m + 1 + 1)] else []) ++
    (List.range (a - 1 - (2 * m + 1 + 1))).flatMap
      (fun k => [a * (4 * m + 5) + (2 * m + 1 + 1 + 1 + k),
                 a * (4 * m + 4) + (2 * m + 1 + 1 + 1 + k)])

/-- Corner segment, `a` odd: `(2a,0),(2a+1,0)`, descent pairs
`(2a-1,r),(2a,r)` for `r = a-1..1` (shared endpoint), then `(2a-1,0),(2a-2,0)`. -/
def cornerOddU (a : ℕ) : List ℕ :=
  [a * (2 * a) + 0, a * (2 * a + 1) + 0] ++
    (List.range (a - 1)).flatMap
      (fun k => [a * (2 * a - 1) + (a - 1 - k), a * (2 * a) + (a - 1 - k)]) ++
    [a * (2 * a - 1) + 0, a * (2 * a - 2) + 0]

/-- Corner segment, `a` even: `(2a+1,0),(2a,0)`. -/
def cornerEvenU (a : ℕ) : List ℕ :=
  [a * (2 * a + 1) + 0, a * (2 * a) + 0]

/-- Corner segment by parity. -/
def cornerU (a : ℕ) : List ℕ :=
  if Odd a then cornerOddU a else cornerEvenU a

/-- Descending segment `D_m`, `c = 4m+2`, `t = 2m+1`: pairs `(c,r),(c+1,r)`
for `r = a-1..t+1`; single `(c,t)`; if `m = 0` then `(1,0)`, else pairs
`(c-1,r),(c,r)` for `r = t-1..1` then `(c-1,0),(c-2,0)`. -/
def dSegU (a m : ℕ) : List ℕ :=
  (List.range (a - 1 - (2 * m + 1))).flatMap
      (fun k => [a * (4 * m + 2) + (a - 1 - k), a * (4 * m + 3) + (a - 1 - k)]) ++
    [a * (4 * m + 2) + (2 * m + 1)] ++
    (if m = 0 then [a * 1 + 0]
     else (List.range (2 * m)).flatMap
            (fun k => [a * (4 * m + 1) + (2 * m - k), a * (4 * m + 2) + (2 * m - k)]) ++
          [a * (4 * m + 1) + 0, a * (4 * m) + 0])

/-- The full value tour: `Head ++ A_0..A_{Q-1} ++ Corner ++ D_{Q-1}..D_0`. -/
def tourValsU (a : ℕ) : List ℕ :=
  headSegU a ++ (List.range (a / 2)).flatMap (aSegU a) ++ cornerU a ++
    (List.range (a / 2)).flatMap (fun j => dSegU a (a / 2 - 1 - j))

theorem mem_headSegU {a v : ℕ} : v ∈ headSegU a ↔
    v = a * 0 + 0 ∨ ∃ k, k < a - 1 ∧ (v = a * 1 + (k + 1) ∨ v = a * 0 + (k + 1)) := by
  simp only [headSegU, List.mem_append, List.mem_cons,
    List.mem_flatMap, List.mem_range, not_false_eq_true, or_true, List.mem_nil_iff,
    or_false]

theorem mem_aSegU {a m v : ℕ} : v ∈ aSegU a m ↔
    v = a * (4 * m + 2) + 0 ∨ v = a * (4 * m + 3) + 0 ∨
    (∃ k, k < 2 * m + 1 ∧ (v = a * (4 * m + 4) + (k + 1) ∨
      v = a * (4 * m + 3) + (k + 1))) ∨
    (2 * m + 1 + 1 ≤ a - 1 ∧ v = a * (4 * m + 4) + (2 * m + 1 + 1)) ∨
    (∃ k, k < a - 1 - (2 * m + 1 + 1) ∧ (v = a * (4 * m + 5) + (2 * m + 1 + 1 + 1 + k) ∨
      v = a * (4 * m + 4) + (2 * m + 1 + 1 + 1 + k))) := by
  simp only [aSegU, List.mem_append, List.mem_cons,
    List.mem_flatMap, List.mem_range, not_false_eq_true, or_true, List.mem_nil_iff,
    or_false, or_assoc]
  by_cases h : 2 * m + 1 + 1 ≤ a - 1 <;> simp [h, or_assoc]

theorem mem_cornerOddU {a v : ℕ} : v ∈ cornerOddU a ↔
    v = a * (2 * a) + 0 ∨ v = a * (2 * a + 1) + 0 ∨
    (∃ k, k < a - 1 ∧ (v = a * (2 * a - 1) + (a - 1 - k) ∨
      v = a * (2 * a) + (a - 1 - k))) ∨
    v = a * (2 * a - 1) + 0 ∨ v = a * (2 * a - 2) + 0 := by
  simp only [cornerOddU, List.mem_append, List.mem_cons,
    List.mem_flatMap, List.mem_range, not_false_eq_true, or_true, List.mem_nil_iff,
    or_false, or_assoc]

theorem mem_cornerEvenU {a v : ℕ} : v ∈ cornerEvenU a ↔
    v = a * (2 * a + 1) + 0 ∨ v = a * (2 * a) + 0 := by
  simp only [cornerEvenU, List.mem_cons, List.mem_nil_iff, or_false]

theorem mem_dSegU {a m v : ℕ} : v ∈ dSegU a m ↔
    (∃ k, k < a - 1 - (2 * m + 1) ∧ (v = a * (4 * m + 2) + (a - 1 - k) ∨
      v = a * (4 * m + 3) + (a - 1 - k))) ∨
    v = a * (4 * m + 2) + (2 * m + 1) ∨
    (m = 0 ∧ v = a * 1 + 0) ∨
    (m ≠ 0 ∧ ((∃ k, k < 2 * m ∧ (v = a * (4 * m + 1) + (2 * m - k) ∨
      v = a * (4 * m + 2) + (2 * m - k))) ∨
     v = a * (4 * m + 1) + 0 ∨ v = a * (4 * m) + 0)) := by
  simp only [dSegU, List.mem_append, List.mem_cons,
    List.mem_flatMap, List.mem_range, not_false_eq_true, or_true, List.mem_nil_iff,
    or_false, or_assoc]
  by_cases h : m = 0 <;> simp [h, or_assoc]

/-! ## Coordinate injectivity: `a*u + r` with `r < a` determines `(u, r)` -/

theorem coord_inj_succ {a u₁ u₂ r₁ r₂ : ℕ} (ha : 1 ≤ a)
    (h₁ : r₁ < a) (h₂ : r₂ < a) (he : a * u₁ + r₁ = a * u₂ + r₂) :
    u₁ = u₂ ∧ r₁ = r₂ := by
  have hdiv : u₁ = u₂ := by
    have d₁ : (a * u₁ + r₁) / a = u₁ := by
      rw [show a * u₁ + r₁ = r₁ + a * u₁ from Nat.add_comm _ _,
        Nat.add_mul_div_left _ _ (show 0 < a by omega), Nat.div_eq_of_lt h₁, zero_add]
    have d₂ : (a * u₂ + r₂) / a = u₂ := by
      rw [show a * u₂ + r₂ = r₂ + a * u₂ from Nat.add_comm _ _,
        Nat.add_mul_div_left _ _ (show 0 < a by omega), Nat.div_eq_of_lt h₂, zero_add]
    have hcc := congrArg (fun x => x / a) he
    rw [d₁, d₂] at hcc
    exact hcc
  refine ⟨hdiv, ?_⟩
  rw [hdiv] at he
  exact Nat.add_left_cancel he

theorem coord_ne_of_eq {a u₁ u₂ r₁ r₂ : ℕ} (ha : 1 ≤ a)
    (h₁ : r₁ < a) (h₂ : r₂ < a) (he : a * u₁ + r₁ = a * u₂ + r₂) :
    u₁ = u₂ ∧ r₁ = r₂ :=
  coord_inj_succ ha h₁ h₂ he

/-! ## Bound-generalised `pmap` transfers (from `Leaper_DiagThresh`, `n` arbitrary) -/

theorem adj_of_valRel_gen {a n : ℕ} {x y : Fin n} (h : valRel a x.val y.val)
    (hne : x.val ≠ y.val) : (piGraph a (a + 1) n).Adj x y := by
  rw [piGraph_adj]
  exact ⟨fun he => hne (by rw [he]), h⟩

theorem nodup_pmap_fin_gen {n : ℕ} {l : List ℕ} (hl : l.Nodup)
    (h : ∀ v ∈ l, v < n) :
    (l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.pmap_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun v hv => h v (List.mem_cons_of_mem x hv))⟩
    intro hmem
    rw [List.mem_pmap] at hmem
    obtain ⟨y, hymem, hyeq⟩ := hmem
    have hxy : y = x := congrArg Fin.val hyeq
    exact hl.1 (hxy ▸ hymem)

theorem pmap_append_fin_gen {n : ℕ} :
    ∀ (l₁ l₂ : List ℕ) (h : ∀ v ∈ l₁ ++ l₂, v < n),
    ((l₁ ++ l₂).pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h) =
    (l₁.pmap (fun v hv => (⟨v, hv⟩ : Fin n))
      (fun v hv => h v (List.mem_append_left l₂ hv))) ++
    (l₂.pmap (fun v hv => (⟨v, hv⟩ : Fin n))
      (fun v hv => h v (List.mem_append_right l₁ hv))) := by
  intro l₁ l₂ h
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.pmap_cons, List.cons_append]
    congr 1
    exact ih (fun v hv => h v (List.mem_cons_of_mem x hv))

theorem infix_pmap_fin_of_gen {n : ℕ} {l : List ℕ} (h : ∀ v ∈ l, v < n)
    {x y : ℕ} (hx : x < n) (hy : y < n)
    (hin : [x, y] <:+: l) :
    [(⟨x, hx⟩ : Fin n), ⟨y, hy⟩] <:+:
      l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h := by
  obtain ⟨s, t, hst⟩ := hin
  have hs : ∀ v ∈ s, v < n := fun v hv => h v (by
    rw [← hst]; exact List.mem_append_left _ (List.mem_append_left _ hv))
  have ht : ∀ v ∈ t, v < n := fun v hv => h v (by
    rw [← hst]; exact List.mem_append_right _ hv)
  refine ⟨s.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) hs,
    t.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) ht, ?_⟩
  simp only [← hst, pmap_append_fin_gen, List.pmap_cons, List.pmap_nil, List.nil_append]

theorem infix_pmap_fin_gen {n : ℕ} {l : List ℕ} (h : ∀ v ∈ l, v < n)
    {u v : Fin n}
    (hin : [u, v] <:+: l.pmap (fun w hw => (⟨w, hw⟩ : Fin n)) h) :
    [u.val, v.val] <:+: l := by
  have hmap : ∀ (l : List ℕ) (h : ∀ v ∈ l, v < n),
      (l.pmap (fun w hw => (⟨w, hw⟩ : Fin n)) h).map Fin.val = l := by
    intro l h
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih (fun v hv => h v (List.mem_cons_of_mem x hv))]
  obtain ⟨s, t, hst⟩ := hin
  refine ⟨s.map Fin.val, t.map Fin.val, ?_⟩
  have hcc := congrArg (List.map Fin.val) hst
  simp only [List.map_append, List.map_cons, List.map_singleton, hmap] at hcc
  exact hcc

theorem chain_pmap_fin_gen {a n : ℕ} (ha1 : 1 ≤ a) {l : List ℕ}
    (hchain : l.IsChain (valRel a)) (h : ∀ v ∈ l, v < n) :
    (l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h).IsChain
      (piGraph a (a + 1) n).Adj := by
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro i hi
  rw [List.length_pmap] at hi
  have hrel := hchain i hi
  have hmem1 : (l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h)[i]'(by
      rw [List.length_pmap]; exact by omega) =
      ⟨l[i]'(by omega), h _ (List.getElem_mem (by omega))⟩ := by
    rw [List.getElem_pmap]
  have hmem2 : (l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h)[i + 1]'(by
      rw [List.length_pmap]; exact by omega) =
      ⟨l[i + 1]'(by omega), h _ (List.getElem_mem (by omega))⟩ := by
    rw [List.getElem_pmap]
  rw [hmem1, hmem2]
  refine adj_of_valRel_gen ?_ ?_
  · simp only [Fin.val_mk]
    exact hrel
  · intro heq
    have hne : l[i] ≠ l[i + 1] := by
      intro hcon
      have hrel' : l[i] + a = l[i + 1] ∨ l[i + 1] + a = l[i] ∨
          l[i] + (a + 1) = l[i + 1] ∨ l[i + 1] + (a + 1) = l[i] := hrel
      rcases hrel' with h | h | h | h <;> omega
    exact hne heq

theorem getLast_pmap_fin_val_gen {n : ℕ} :
    ∀ (l : List ℕ) (h : ∀ v ∈ l, v < n) (hne : l ≠ [])
      (hne' : l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h ≠ []),
    ((l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h).getLast hne').val =
      l.getLast hne := by
  intro l h hne hne'
  rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
  simp only [List.length_pmap, List.getElem_pmap]

theorem head_pmap_fin_val_gen {n : ℕ} :
    ∀ (l : List ℕ) (h : ∀ v ∈ l, v < n) (hne : l ≠ [])
      (hne' : l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h ≠ []),
    ((l.pmap (fun v hv => (⟨v, hv⟩ : Fin n)) h).head hne').val =
      l.head hne := by
  intro l h hne hne'
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs => simp [List.pmap_cons]

/-! ## Segment nodup -/

theorem headSegU_nodup {a : ℕ} (ha : 2 ≤ a) : (headSegU a).Nodup := by
  have hp := pairs_nodup (f := fun k => a * 1 + (k + 1)) (g := fun k => a * 0 + (k + 1))
    (a - 1)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 1)
        (u₂ := 1) (r₁ := k₁ + 1) (r₂ := k₂ + 1) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 0)
        (u₂ := 0) (r₁ := k₁ + 1) (r₂ := k₂ + 1) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 1)
        (u₂ := 0) (r₁ := k₁ + 1) (r₂ := k₂ + 1) (by omega) (by omega) he
      omega)
  unfold headSegU
  rw [List.nodup_append]
  refine ⟨by simp, hp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_singleton] at hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
    List.mem_nil_iff, or_false] at hy
  obtain ⟨k, hk, h | h⟩ := hy
  · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 0)
      (u₂ := 1) (r₁ := 0) (r₂ := k + 1) (by omega) (by omega)
      (hx.symm.trans (hxy.trans h))
    omega
  · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 0)
      (u₂ := 0) (r₁ := 0) (r₂ := k + 1) (by omega) (by omega)
      (hx.symm.trans (hxy.trans h))
    omega

theorem cornerEvenU_nodup {a : ℕ} (ha : 2 ≤ a) : (cornerEvenU a).Nodup := by
  unfold cornerEvenU
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
    or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  intro h
  have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a + 1)
    (u₂ := 2 * a) (r₁ := 0) (r₂ := 0) (by omega) (by omega) h
  omega

theorem cornerOddU_nodup {a : ℕ} (ha : 3 ≤ a) : (cornerOddU a).Nodup := by
  have hp := pairs_nodup (f := fun k => a * (2 * a - 1) + (a - 1 - k))
    (g := fun k => a * (2 * a) + (a - 1 - k)) (a - 1)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a - 1)
        (u₂ := 2 * a - 1) (r₁ := a - 1 - k₁) (r₂ := a - 1 - k₂) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a)
        (u₂ := 2 * a) (r₁ := a - 1 - k₁) (r₂ := a - 1 - k₂) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a - 1)
        (u₂ := 2 * a) (r₁ := a - 1 - k₁) (r₂ := a - 1 - k₂) (by omega) (by omega) he
      omega)
  unfold cornerOddU
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
      or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a)
      (u₂ := 2 * a + 1) (r₁ := 0) (r₂ := 0) (by omega) (by omega)
    omega, hp, ?_⟩, by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
      or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a - 1)
      (u₂ := 2 * a - 2) (r₁ := 0) (r₂ := 0) (by omega) (by omega)
    omega, ?_⟩
  · intro x hx y hy hxy
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
      List.mem_nil_iff, or_false] at hy
    obtain ⟨k, hk, h | h⟩ := hy
    · rcases hx with hx | hx
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a)
          (u₂ := 2 * a - 1) (r₁ := 0) (r₂ := a - 1 - k) (by omega) (by omega)
          (hx.symm.trans (hxy.trans h))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a + 1)
          (u₂ := 2 * a - 1) (r₁ := 0) (r₂ := a - 1 - k) (by omega) (by omega)
          (hx.symm.trans (hxy.trans h))
        omega
    · rcases hx with hx | hx
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a)
          (u₂ := 2 * a) (r₁ := 0) (r₂ := a - 1 - k) (by omega) (by omega)
          (hx.symm.trans (hxy.trans h))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a + 1)
          (u₂ := 2 * a) (r₁ := 0) (r₂ := a - 1 - k) (by omega) (by omega)
          (hx.symm.trans (hxy.trans h))
        omega
  · intro x hx y hy hxy
    rw [List.mem_append] at hx
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hy
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a)
          (u₂ := 2 * a - 1) (r₁ := 0) (r₂ := 0) (by omega) (by omega)
          (hx.symm.trans (hxy.trans hy))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a)
          (u₂ := 2 * a - 2) (r₁ := 0) (r₂ := 0) (by omega) (by omega)
          (hx.symm.trans (hxy.trans hy))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a + 1)
          (u₂ := 2 * a - 1) (r₁ := 0) (r₂ := 0) (by omega) (by omega)
          (hx.symm.trans (hxy.trans hy))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a + 1)
          (u₂ := 2 * a - 2) (r₁ := 0) (r₂ := 0) (by omega) (by omega)
          (hx.symm.trans (hxy.trans hy))
        omega
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hx
      obtain ⟨k, hk, h | h⟩ := hx
      · rcases hy with hy | hy
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a - 1)
            (u₂ := 2 * a - 1) (r₁ := a - 1 - k) (r₂ := 0) (by omega) (by omega)
            (h.symm.trans (hxy.trans hy))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a - 1)
            (u₂ := 2 * a - 2) (r₁ := a - 1 - k) (r₂ := 0) (by omega) (by omega)
            (h.symm.trans (hxy.trans hy))
          omega
      · rcases hy with hy | hy
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a)
            (u₂ := 2 * a - 1) (r₁ := a - 1 - k) (r₂ := 0) (by omega) (by omega)
            (h.symm.trans (hxy.trans hy))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 2 * a)
            (u₂ := 2 * a - 2) (r₁ := a - 1 - k) (r₂ := 0) (by omega) (by omega)
            (h.symm.trans (hxy.trans hy))
          omega

theorem aSegU_nodup {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (aSegU a m).Nodup := by
  have hp1 := pairs_nodup (f := fun k => a * (4 * m + 4) + (k + 1))
    (g := fun k => a * (4 * m + 3) + (k + 1)) (2 * m + 1)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 4)
        (u₂ := 4 * m + 4) (r₁ := k₁ + 1) (r₂ := k₂ + 1) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
        (u₂ := 4 * m + 3) (r₁ := k₁ + 1) (r₂ := k₂ + 1) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 4)
        (u₂ := 4 * m + 3) (r₁ := k₁ + 1) (r₂ := k₂ + 1) (by omega) (by omega) he
      omega)
  have hp2 := pairs_nodup (f := fun k => a * (4 * m + 5) + (2 * m + 1 + 1 + 1 + k))
    (g := fun k => a * (4 * m + 4) + (2 * m + 1 + 1 + 1 + k))
    (a - 1 - (2 * m + 1 + 1))
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 5)
        (u₂ := 4 * m + 5) (r₁ := 2 * m + 1 + 1 + 1 + k₁) (r₂ := 2 * m + 1 + 1 + 1 + k₂)
        (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 4)
        (u₂ := 4 * m + 4) (r₁ := 2 * m + 1 + 1 + 1 + k₁) (r₂ := 2 * m + 1 + 1 + 1 + k₂)
        (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 5)
        (u₂ := 4 * m + 4) (r₁ := 2 * m + 1 + 1 + 1 + k₁) (r₂ := 2 * m + 1 + 1 + 1 + k₂)
        (by omega) (by omega) he
      omega)
  have hmid : (if 2 * m + 1 + 1 ≤ a - 1 then [a * (4 * m + 4) + (2 * m + 1 + 1)]
      else ([] : List ℕ)).Nodup := by by_cases h : 2 * m + 1 + 1 ≤ a - 1 <;> simp [h]
  have hpre : ([a * (4 * m + 2) + 0, a * (4 * m + 3) + 0] : List ℕ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
      or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    intro h
    have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
      (u₂ := 4 * m + 3) (r₁ := 0) (r₂ := 0) (by omega) (by omega) h
    omega
  unfold aSegU
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hpre, hp1, ?_⟩, hmid, ?_⟩, hp2, ?_⟩
  · intro x hx y hy hxy
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
      List.mem_nil_iff, or_false] at hy
    obtain ⟨k, hk, h | h⟩ := hy
    · rcases hx with hx | hx
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
          (u₂ := 4 * m + 4) (r₁ := 0) (r₂ := k + 1) (by omega) (by omega)
          (hx.symm.trans (hxy.trans h))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
          (u₂ := 4 * m + 4) (r₁ := 0) (r₂ := k + 1) (by omega) (by omega)
          (hx.symm.trans (hxy.trans h))
        omega
    · rcases hx with hx | hx
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
          (u₂ := 4 * m + 3) (r₁ := 0) (r₂ := k + 1) (by omega) (by omega)
          (hx.symm.trans (hxy.trans h))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
          (u₂ := 4 * m + 3) (r₁ := 0) (r₂ := k + 1) (by omega) (by omega)
          (hx.symm.trans (hxy.trans h))
        omega
  · intro x hx y hy hxy
    simp only [List.mem_append] at hx
    by_cases h : 2 * m + 1 + 1 ≤ a - 1
    · simp only [h, if_true, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        or_false] at hy
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
        rcases hx with hx | hx
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
            (u₂ := 4 * m + 4) (r₁ := 0) (r₂ := 2 * m + 1 + 1) (by omega) (by omega)
            (hx.symm.trans (hxy.trans hy))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
            (u₂ := 4 * m + 4) (r₁ := 0) (r₂ := 2 * m + 1 + 1) (by omega) (by omega)
            (hx.symm.trans (hxy.trans hy))
          omega
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
          List.mem_nil_iff, or_false] at hx
        obtain ⟨k, hk, h' | h'⟩ := hx
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 4)
            (u₂ := 4 * m + 4) (r₁ := k + 1) (r₂ := 2 * m + 1 + 1) (by omega) (by omega)
            (h'.symm.trans (hxy.trans hy))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
            (u₂ := 4 * m + 4) (r₁ := k + 1) (r₂ := 2 * m + 1 + 1) (by omega) (by omega)
            (h'.symm.trans (hxy.trans hy))
          omega
    · simp only [h, if_false, List.not_mem_nil] at hy
  · intro x hx y hy hxy
    simp only [List.mem_append] at hx
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
      List.mem_nil_iff, or_false] at hy
    obtain ⟨k, hk, h | h⟩ := hy
    · rcases hx with (hx | hx) | hx
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
        rcases hx with hx | hx
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
            (u₂ := 4 * m + 5) (r₁ := 0) (r₂ := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
            (hx.symm.trans (hxy.trans h))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
            (u₂ := 4 * m + 5) (r₁ := 0) (r₂ := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
            (hx.symm.trans (hxy.trans h))
          omega
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
          List.mem_nil_iff, or_false] at hx
        obtain ⟨k', hk', h' | h'⟩ := hx
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 4)
            (u₂ := 4 * m + 5) (r₁ := k' + 1) (r₂ := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
            (h'.symm.trans (hxy.trans h))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
            (u₂ := 4 * m + 5) (r₁ := k' + 1) (r₂ := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
            (h'.symm.trans (hxy.trans h))
          omega
      · by_cases h2 : 2 * m + 1 + 1 ≤ a - 1
        · simp only [h2, if_true, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
            or_false] at hx
          have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 4)
              (u₂ := 4 * m + 5) (r₁ := 2 * m + 1 + 1) (r₂ := 2 * m + 1 + 1 + 1 + k)
              (by omega) (by omega) (hx.symm.trans (hxy.trans h))
          omega
        · simp only [h2, if_false, List.not_mem_nil] at hx
    · rcases hx with (hx | hx) | hx
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
        rcases hx with hx | hx
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
            (u₂ := 4 * m + 4) (r₁ := 0) (r₂ := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
            (hx.symm.trans (hxy.trans h))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
            (u₂ := 4 * m + 4) (r₁ := 0) (r₂ := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
            (hx.symm.trans (hxy.trans h))
          omega
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
          List.mem_nil_iff, or_false] at hx
        obtain ⟨k', hk', h' | h'⟩ := hx
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 4)
            (u₂ := 4 * m + 4) (r₁ := k' + 1) (r₂ := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
            (h'.symm.trans (hxy.trans h))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
            (u₂ := 4 * m + 4) (r₁ := k' + 1) (r₂ := 2 * m + 1 + 1 + 1 + k) (by omega) (by omega)
            (h'.symm.trans (hxy.trans h))
          omega
      · by_cases h2 : 2 * m + 1 + 1 ≤ a - 1
        · simp only [h2, if_true, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
            or_false] at hx
          have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 4)
              (u₂ := 4 * m + 4) (r₁ := 2 * m + 1 + 1) (r₂ := 2 * m + 1 + 1 + 1 + k)
              (by omega) (by omega) (hx.symm.trans (hxy.trans h))
          omega
        · simp only [h2, if_false, List.not_mem_nil] at hx

theorem dSegU_nodup {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (dSegU a m).Nodup := by
  have hpm := pairs_nodup (f := fun k => a * (4 * m + 2) + (a - 1 - k))
    (g := fun k => a * (4 * m + 3) + (a - 1 - k)) (a - 1 - (2 * m + 1))
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
        (u₂ := 4 * m + 2) (r₁ := a - 1 - k₁) (r₂ := a - 1 - k₂) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
        (u₂ := 4 * m + 3) (r₁ := a - 1 - k₁) (r₂ := a - 1 - k₂) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
        (u₂ := 4 * m + 3) (r₁ := a - 1 - k₁) (r₂ := a - 1 - k₂) (by omega) (by omega) he
      omega)
  have hpt := pairs_nodup (f := fun k => a * (4 * m + 1) + (2 * m - k))
    (g := fun k => a * (4 * m + 2) + (2 * m - k)) (2 * m)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 1)
        (u₂ := 4 * m + 1) (r₁ := 2 * m - k₁) (r₂ := 2 * m - k₂) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
        (u₂ := 4 * m + 2) (r₁ := 2 * m - k₁) (r₂ := 2 * m - k₂) (by omega) (by omega) he
      omega)
    (by
      intro k₁ k₂ h1 h2 he
      have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 1)
        (u₂ := 4 * m + 2) (r₁ := 2 * m - k₁) (r₂ := 2 * m - k₂) (by omega) (by omega) he
      omega)
  unfold dSegU
  by_cases hm0 : m = 0
  · subst hm0
    simp only [if_pos rfl]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hpm, by simp, ?_⟩, by simp, ?_⟩
    · intro x hx y hy hxy
      have hy' : y ∈ [a * (4 * 0 + 2) + (2 * 0 + 1)] := hy
      rw [List.mem_singleton] at hy'
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hx
      obtain ⟨k, hk, h | h⟩ := hx
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * 0 + 2)
          (u₂ := 4 * 0 + 2) (r₁ := a - 1 - k) (r₂ := 2 * 0 + 1) (by omega) (by omega)
          (h.symm.trans (hxy.trans hy'))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * 0 + 3)
          (u₂ := 4 * 0 + 2) (r₁ := a - 1 - k) (r₂ := 2 * 0 + 1) (by omega) (by omega)
          (h.symm.trans (hxy.trans hy'))
        omega
    · intro x hx y hy hxy
      simp only [List.mem_append] at hx
      have hy' : y ∈ [a * 1 + 0] := by
        have hmem : y ∈ (if (0 : ℕ) = 0 then [a * 1 + 0]
          else (List.range (2 * 0)).flatMap
            (fun k => [a * (4 * 0 + 1) + (2 * 0 - k), a * (4 * 0 + 2) + (2 * 0 - k)]) ++
          [a * (4 * 0 + 1) + 0, a * (4 * 0) + 0]) := hy
        simpa using hmem
      rw [List.mem_singleton] at hy'
      rcases hx with hx | hx
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
          List.mem_nil_iff, or_false] at hx
        obtain ⟨k, hk, h | h⟩ := hx
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * 0 + 2)
            (u₂ := 1) (r₁ := a - 1 - k) (r₂ := 0) (by omega) (by omega)
            (h.symm.trans (hxy.trans hy'))
          omega
        · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * 0 + 3)
            (u₂ := 1) (r₁ := a - 1 - k) (r₂ := 0) (by omega) (by omega)
            (h.symm.trans (hxy.trans hy'))
          omega
      · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
        have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * 0 + 2)
          (u₂ := 1) (r₁ := 2 * 0 + 1) (r₂ := 0) (by omega) (by omega)
          (hx.symm.trans (hxy.trans hy'))
        omega
  · simp only [if_neg hm0]
    have htail : ((List.range (2 * m)).flatMap
        (fun k => [a * (4 * m + 1) + (2 * m - k), a * (4 * m + 2) + (2 * m - k)]) ++
        [a * (4 * m + 1) + 0, a * (4 * m) + 0]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hpt, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
          or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        intro h
        have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 1)
          (u₂ := 4 * m) (r₁ := 0) (r₂ := 0) (by omega) (by omega) h
        omega
      · intro x hx y hy hxy
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
          List.mem_nil_iff, or_false] at hx
        simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hy
        obtain ⟨k, hk, h | h⟩ := hx
        · rcases hy with hy | hy
          · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 1)
              (u₂ := 4 * m + 1) (r₁ := 2 * m - k) (r₂ := 0) (by omega) (by omega)
              (h.symm.trans (hxy.trans hy))
            omega
          · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 1)
              (u₂ := 4 * m) (r₁ := 2 * m - k) (r₂ := 0) (by omega) (by omega)
              (h.symm.trans (hxy.trans hy))
            omega
        · rcases hy with hy | hy
          · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
              (u₂ := 4 * m + 1) (r₁ := 2 * m - k) (r₂ := 0) (by omega) (by omega)
              (h.symm.trans (hxy.trans hy))
            omega
          · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
              (u₂ := 4 * m) (r₁ := 2 * m - k) (r₂ := 0) (by omega) (by omega)
              (h.symm.trans (hxy.trans hy))
            omega
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hpm, by simp, ?_⟩, htail, ?_⟩
    · intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hx
      obtain ⟨k, hk, h | h⟩ := hx
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
          (u₂ := 4 * m + 2) (r₁ := a - 1 - k) (r₂ := 2 * m + 1) (by omega) (by omega)
          (h.symm.trans (hxy.trans hy))
        omega
      · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
          (u₂ := 4 * m + 2) (r₁ := a - 1 - k) (r₂ := 2 * m + 1) (by omega) (by omega)
          (h.symm.trans (hxy.trans hy))
        omega
    · intro x hx y hy hxy
      simp only [List.mem_append] at hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false, List.mem_append] at hy
      rcases hy with (⟨k, hk, h | h⟩ | h)
      · rcases hx with hx | hx
        · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
            List.mem_nil_iff, or_false] at hx
          obtain ⟨k', hk', h' | h'⟩ := hx
          · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
              (u₂ := 4 * m + 1) (r₁ := a - 1 - k') (r₂ := 2 * m - k) (by omega) (by omega)
              (h'.symm.trans (hxy.trans h))
            omega
          · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
              (u₂ := 4 * m + 1) (r₁ := a - 1 - k') (r₂ := 2 * m - k) (by omega) (by omega)
              (h'.symm.trans (hxy.trans h))
            omega
        · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
          have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
            (u₂ := 4 * m + 1) (r₁ := 2 * m + 1) (r₂ := 2 * m - k) (by omega) (by omega)
            (hx.symm.trans (hxy.trans h))
          omega
      · rcases hx with hx | hx
        · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
            List.mem_nil_iff, or_false] at hx
          obtain ⟨k', hk', h' | h'⟩ := hx
          · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
              (u₂ := 4 * m + 2) (r₁ := a - 1 - k') (r₂ := 2 * m - k) (by omega) (by omega)
              (h'.symm.trans (hxy.trans h))
            omega
          · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
              (u₂ := 4 * m + 2) (r₁ := a - 1 - k') (r₂ := 2 * m - k) (by omega) (by omega)
              (h'.symm.trans (hxy.trans h))
            omega
        · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
          have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
            (u₂ := 4 * m + 2) (r₁ := 2 * m + 1) (r₂ := 2 * m - k) (by omega) (by omega)
            (hx.symm.trans (hxy.trans h))
          omega
      · rcases h with hy | hy
        · rcases hx with hx | hx
          · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
              List.mem_nil_iff, or_false] at hx
            obtain ⟨k', hk', h' | h'⟩ := hx
            · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
                (u₂ := 4 * m + 1) (r₁ := a - 1 - k') (r₂ := 0) (by omega) (by omega)
                (h'.symm.trans (hxy.trans hy))
              omega
            · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
                (u₂ := 4 * m + 1) (r₁ := a - 1 - k') (r₂ := 0) (by omega) (by omega)
                (h'.symm.trans (hxy.trans hy))
              omega
          · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
            have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
              (u₂ := 4 * m + 1) (r₁ := 2 * m + 1) (r₂ := 0) (by omega) (by omega)
              (hx.symm.trans (hxy.trans hy))
            omega
        · rcases hx with hx | hx
          · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
              List.mem_nil_iff, or_false] at hx
            obtain ⟨k', hk', h' | h'⟩ := hx
            · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
                (u₂ := 4 * m) (r₁ := a - 1 - k') (r₂ := 0) (by omega) (by omega)
                (h'.symm.trans (hxy.trans hy))
              omega
            · have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 3)
                (u₂ := 4 * m) (r₁ := a - 1 - k') (r₂ := 0) (by omega) (by omega)
                (h'.symm.trans (hxy.trans hy))
              omega
          · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
            have hc := coord_inj_succ (show 1 ≤ a by omega) (a := a) (u₁ := 4 * m + 2)
              (u₂ := 4 * m) (r₁ := 2 * m + 1) (r₂ := 0) (by omega) (by omega)
              (hx.symm.trans (hxy.trans hy))
            omega

/-! ## Segment lengths -/

theorem flatMap_pair_length {f g : ℕ → ℕ} (m : ℕ) :
    ((List.range m).flatMap (fun k => [f k, g k])).length = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    show 2 * m + 2 = 2 * (m + 1)
    omega

theorem headSegU_length {a : ℕ} (ha : 2 ≤ a) : (headSegU a).length = 2 * a - 1 := by
  simp only [headSegU, List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_pair_length]
  omega

theorem aSegU_length {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (aSegU a m).length = if 2 * m + 1 = a - 1 then 2 * a else 2 * a - 1 := by
  simp only [aSegU, List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_pair_length, flatMap_pair_length]
  by_cases h : 2 * m + 1 + 1 ≤ a - 1
  · simp only [h, if_true, List.length_singleton, List.length_nil]
    by_cases h2 : 2 * m + 1 = a - 1
    · omega
    · simp only [h2, if_false]
      omega
  · simp only [h, if_false, List.length_nil]
    have h2 : 2 * m + 1 = a - 1 := by omega
    simp only [h2, if_true]
    omega

theorem dSegU_length {a m : ℕ} (ha : 2 ≤ a) (hm : 2 * m + 1 ≤ a - 1) :
    (dSegU a m).length = if m = 0 then 2 * a - 2 else 2 * a - 1 := by
  simp only [dSegU, List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_pair_length]
  by_cases h : m = 0
  · subst h
    simp only [if_true, List.length_singleton, List.length_cons, List.length_nil]
    have h2 : (a - 1 - (2 * 0 + 1)) = a - 2 := by omega
    rw [h2]
    omega
  · simp only [h, if_false, List.length_append]
    rw [flatMap_pair_length]
    simp only [List.length_cons, List.length_singleton, List.length_nil]
    omega

theorem cornerOddU_length {a : ℕ} (ha : 2 ≤ a) :
    (cornerOddU a).length = 2 * a + 2 := by
  simp only [cornerOddU, List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_pair_length]
  omega

theorem cornerEvenU_length {a : ℕ} : (cornerEvenU a).length = 2 := rfl

theorem cornerU_length {a : ℕ} (ha : 2 ≤ a) :
    (cornerU a).length = if Odd a then 2 * a + 2 else 2 := by
  unfold cornerU
  by_cases h : Odd a
  · simp only [h, if_true]
    exact cornerOddU_length ha
  · simp only [h, if_false]
    rfl

theorem tourValsU_length {a : ℕ} (ha : 2 ≤ a) :
    (tourValsU a).length = a * (2 * a + 1) + 1 := by
  have hQ2 : 2 * (a / 2) = a ∨ 2 * (a / 2) + 1 = a := by omega
  have key : ∀ j, j ≤ a / 2 - 1 →
      (aSegU a j).length + (dSegU a j).length + (if j = 0 then (1 : ℕ) else 0) =
        (4 * a - 2) + (if j = a / 2 - 1 ∧ ¬ Odd a then (1 : ℕ) else 0) := by
    intro j hj
    have hja : 2 * j + 1 ≤ a - 1 := by omega
    rw [aSegU_length ha hja, dSegU_length ha hja]
    by_cases hju : j = a / 2 - 1 ∧ ¬ Odd a
    · have hje : a = 2 * j + 2 := by
        have hodd : ¬ Odd a := hju.2
        have hJU : 2 * (a / 2) = a := by
          rcases Nat.even_or_odd a with he | ho
          · obtain ⟨k, hk⟩ := he
            rw [hk]
            omega
          · exact absurd ho hodd
        omega
      have ht : 2 * j + 1 = a - 1 := by omega
      rw [if_pos ht, if_pos hju]
      by_cases hj0 : j = 0
      · rw [if_pos hj0, if_pos hj0]
        omega
      · rw [if_neg hj0, if_neg hj0]
        omega
    · rw [if_neg hju]
      have ht : 2 * j + 1 ≠ a - 1 := by
        intro ht
        apply hju
        refine ⟨by omega, ?_⟩
        intro hodd
        obtain ⟨k, hk⟩ := hodd
        omega
      rw [if_neg ht]
      by_cases hj0 : j = 0
      · rw [if_pos hj0, if_pos hj0]
        omega
      · rw [if_neg hj0, if_neg hj0]
        omega
  have hsum_rev : ∀ (f : ℕ → ℕ) (Q : ℕ),
      ((List.range Q).map fun j => f (Q - 1 - j)).sum =
        ((List.range Q).map f).sum := by
    intro f Q
    have h1 : ((List.range Q).map fun j => f (Q - 1 - j)) =
        ((List.range Q).map f).reverse := by
      rw [List.range_eq_range', ← List.map_reverse, List.reverse_range',
        ← List.range_eq_range', List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, zero_add]
    rw [h1, List.sum_reverse]
  have hsumD : ((List.range (a / 2)).flatMap (fun j => dSegU a (a / 2 - 1 - j))).length =
      ((List.range (a / 2)).map fun j => (dSegU a (a / 2 - 1 - j)).length).sum := by
    rw [List.length_flatMap]
  have hsumA : ((List.range (a / 2)).flatMap (aSegU a)).length =
      ((List.range (a / 2)).map fun j => (aSegU a j).length).sum := by
    rw [List.length_flatMap]
  have hpair : ((List.range (a / 2)).map fun j => (aSegU a j).length).sum +
      ((List.range (a / 2)).map fun j => (dSegU a j).length).sum =
      ((List.range (a / 2)).map fun j => (aSegU a j).length + (dSegU a j).length).sum := by
    rw [← List.sum_map_add]
  have htotal : ((List.range (a / 2)).map fun j => (aSegU a j).length + (dSegU a j).length).sum + 1 =
      (a / 2) * (4 * a - 2) + (if Odd a then 0 else 1) := by
    have hsum_if_eq : ∀ (Q c : ℕ),
        ((List.range Q).map fun j => if j = c then (1 : ℕ) else 0).sum =
          if c < Q then 1 else 0 := by
      intro Q c
      induction Q with
      | zero => simp
      | succ Q ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        by_cases h : c < Q
        · have h2 : ¬ Q = c := by omega
          have h3 : c < Q + 1 := by omega
          simp only [h, if_true, h2, ite_false, h3, add_zero]
        · by_cases h2 : Q = c
          · subst h2
            simp
          · have h3 : ¬ c < Q + 1 := by omega
            simp only [h, if_false, h2, h3, add_zero]
    have h1Q : ∀ (Q : ℕ),
        ((List.range Q).map fun j => if j = a / 2 - 1 ∧ ¬ Odd a then (1 : ℕ) else 0).sum =
          if (a / 2 - 1) < Q ∧ ¬ Odd a then 1 else 0 := by
      intro Q
      by_cases hcond : (a / 2 - 1) < Q ∧ ¬ Odd a
      · have hcount : ∀ x ∈ List.range Q,
            (if x = a / 2 - 1 ∧ ¬ Odd a then (1 : ℕ) else 0) =
              if x = (a / 2 - 1) then 1 else 0 := by
          intro x _
          by_cases hx : x = a / 2 - 1 <;> simp [hx, hcond.2]
        have hmap_congr : ((List.range Q).map fun j =>
              if j = a / 2 - 1 ∧ ¬ Odd a then (1 : ℕ) else 0) =
            ((List.range Q).map fun j => if j = (a / 2 - 1) then (1 : ℕ) else 0) := by
          apply List.map_congr_left
          intro j hj
          exact hcount j hj
        rw [if_pos hcond, hmap_congr, hsum_if_eq]
        simp [hcond.1]
      · rw [if_neg hcond]
        rw [List.sum_eq_zero]
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨j, hj, hjx⟩ := hx
        by_cases hx2 : j = a / 2 - 1 ∧ ¬ Odd a
        · exact absurd ⟨by omega, hx2.2⟩ hcond
        · rw [if_neg hx2] at hjx
          exact hjx.symm
    have h2Q : ∀ (Q : ℕ),
        ((List.range Q).map fun j => if j = 0 then (1 : ℕ) else 0).sum =
          if 0 < Q then 1 else 0 := fun Q => hsum_if_eq Q 0
    have hsum_ind : ∀ (Q : ℕ), Q ≤ a / 2 →
        ((List.range Q).map fun j => (aSegU a j).length + (dSegU a j).length).sum +
            ((List.range Q).map fun j => if j = 0 then (1 : ℕ) else 0).sum =
          Q * (4 * a - 2) +
            ((List.range Q).map fun j =>
              if j = a / 2 - 1 ∧ ¬ Odd a then (1 : ℕ) else 0).sum := by
      intro Q
      induction Q with
      | zero => intro _; simp
      | succ Q ih =>
        intro hQle
        have hQle' : Q ≤ a / 2 := by omega
        have ih' := ih hQle'
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_cons,
          List.sum_nil]
        have hkey := key Q (by omega)
        have hmul : (Q + 1) * (4 * a - 2) = Q * (4 * a - 2) + (4 * a - 2) := by ring
        rw [hmul]
        by_cases hju : Q = a / 2 - 1 ∧ ¬ Odd a
        · rw [if_pos hju] at hkey
          rw [if_pos hju]
          by_cases hj0 : Q = 0
          · rw [if_pos hj0] at hkey
            rw [if_pos hj0]
            omega
          · rw [if_neg hj0] at hkey
            rw [if_neg hj0]
            omega
        · rw [if_neg hju] at hkey
          rw [if_neg hju]
          by_cases hj0 : Q = 0
          · rw [if_pos hj0] at hkey
            rw [if_pos hj0]
            omega
          · rw [if_neg hj0] at hkey
            rw [if_neg hj0]
            omega
    have hind := hsum_ind (a / 2) le_rfl
    have h1 := h1Q (a / 2)
    have h2 := h2Q (a / 2)
    have hpos : 0 < a / 2 := by omega
    have hlast : (a / 2 - 1) < a / 2 := by omega
    by_cases hodd : Odd a
    · rw [if_pos hpos] at h2
      have hnlast : ¬ ((a / 2 - 1) < a / 2 ∧ ¬ Odd a) := by
        intro hc
        exact hc.2 hodd
      rw [if_neg hnlast] at h1
      rw [if_pos hodd]
      omega
    · rw [if_pos hpos] at h2
      have hlast' : (a / 2 - 1) < a / 2 ∧ ¬ Odd a := ⟨hlast, hodd⟩
      rw [if_pos hlast'] at h1
      rw [if_neg hodd]
      omega
  have hsum_eq : ((List.range (a / 2)).map fun j => (aSegU a j).length).sum +
      ((List.range (a / 2)).map fun j => (dSegU a j).length).sum + 1 =
      (a / 2) * (4 * a - 2) + (if Odd a then 0 else 1) := by
    rw [hpair]
    exact htotal
  unfold tourValsU
  simp only [List.length_append, headSegU_length ha, cornerU_length ha, hsumA, hsumD,
    hsum_rev (fun j => (dSegU a j).length) (a / 2)]
  by_cases hodd : Odd a
  · simp only [hodd, if_true]
    have h2q : 2 * (a / 2) = a - 1 := by
      rcases hQ2 with h | h
      · obtain ⟨k, hk⟩ := hodd
        omega
      · omega
    have hmm : (a / 2) * 2 = a - 1 := by omega
    have e1 : (a / 2) * (4 * a - 2) = (a / 2) * (2 * (2 * a - 1)) := by
      congr 1
      omega
    have e2 : (a / 2) * (2 * (2 * a - 1)) = (2 * (a / 2)) * (2 * a - 1) := by ring
    have e3 : (2 * (a / 2)) * (2 * a - 1) = (a - 1) * (2 * a - 1) := by rw [h2q]
    have hsq : (a - 1) * (2 * a - 1) + 4 * a = 2 * (a * a) + a + 1 := by
      have s2 : a * (2 * a - 1) = a * (2 * a) - a := by
        rw [Nat.mul_sub, Nat.mul_one]
      have s3 : a * (2 * a) = 2 * (a * a) := by ring
      have s1 : (a - 1) * (2 * a - 1) = a * (2 * a - 1) - (2 * a - 1) := by
        rw [Nat.sub_mul, one_mul]
      have hge : a + (2 * a - 1) ≤ a * (2 * a - 1) + (2 * a - 1) := by
        have h1 : a ≤ a * (2 * a - 1) := by
          rcases Nat.eq_zero_or_pos a with ha0 | hapos
          · omega
          · have h2 : (1 : ℕ) ≤ 2 * a - 1 := by omega
            calc a = a * 1 := by ring
              _ ≤ a * (2 * a - 1) := Nat.mul_le_mul_left a h2
        omega
      have e5 : a * (2 * a) = a * (2 * a - 1) + a := by
        have h6 : (2 * a : ℕ) = (2 * a - 1) + 1 := by omega
        nth_rewrite 1 [h6]
        rw [Nat.mul_add, Nat.mul_one]
      have h1b : (2 * a - 1) ≤ a * (2 * a - 1) := by
        have h2 : (1 : ℕ) ≤ a := by omega
        calc (2 * a - 1) = 1 * (2 * a - 1) := by ring
          _ ≤ a * (2 * a - 1) := Nat.mul_le_mul_right (2 * a - 1) h2
      have hge2 : (a + (2 * a - 1)) ≤ a * (2 * a) := by omega
      omega
    have hsq2 : a * (2 * a + 1) = 2 * (a * a) + a := by ring
    have hsum_eq' : ((List.range (a / 2)).map fun j => (aSegU a j).length).sum +
        ((List.range (a / 2)).map fun j => (dSegU a j).length).sum + 1 =
        (a / 2) * (4 * a - 2) := by
      have h9 := hsum_eq
      rw [if_pos hodd] at h9
      simpa using h9
    have hrev : ((List.range (a / 2)).map fun j => (dSegU a (a / 2 - 1 - j)).length).sum =
        ((List.range (a / 2)).map fun j => (dSegU a j).length).sum :=
      hsum_rev (fun j => (dSegU a j).length) (a / 2)
    have e5 : (a / 2) * (4 * a - 2) = (a - 1) * (2 * a - 1) := by
      rw [e1, e2, e3]
    rw [← e5] at hsq
    have hgoal : (2 * a - 1) + ((List.range (a / 2)).map fun j => (aSegU a j).length).sum +
        (2 * a + 2) + ((List.range (a / 2)).map fun j => (dSegU a j).length).sum =
        a * (2 * a + 1) + 1 := by
      have h1 : (2 * a - 1) + ((List.range (a / 2)).map fun j => (aSegU a j).length).sum +
          (2 * a + 2) + ((List.range (a / 2)).map fun j => (dSegU a j).length).sum =
          (((List.range (a / 2)).map fun j => (aSegU a j).length).sum +
            ((List.range (a / 2)).map fun j => (dSegU a j).length).sum + 1) + 4 * a := by omega
      rw [h1, hsum_eq', hsq, ← hsq2]
    exact hgoal
  · simp only [hodd, if_false, not_false_eq_true, and_true]
    have h2q : 2 * (a / 2) = a := by
      rcases hQ2 with h | h
      · exact h
      · exact absurd ⟨a / 2, by omega⟩ hodd
    have hmm : (a / 2) * 2 = a := by omega
    have e1 : (a / 2) * (4 * a - 2) = (a / 2) * (2 * (2 * a - 1)) := by
      congr 1
      omega
    have e2 : (a / 2) * (2 * (2 * a - 1)) = (2 * (a / 2)) * (2 * a - 1) := by ring
    have e3 : (2 * (a / 2)) * (2 * a - 1) = a * (2 * a - 1) := by rw [h2q]
    have e4 : a * (2 * a + 1) = a * (2 * a - 1) + 2 * a := by
      have h6 : (2 * a + 1 : ℕ) = (2 * a - 1) + 2 := by omega
      rw [h6, Nat.mul_add]
      ring
    have hsum_eq' : ((List.range (a / 2)).map fun j => (aSegU a j).length).sum +
        ((List.range (a / 2)).map fun j => (dSegU a j).length).sum + 1 =
        (a / 2) * (4 * a - 2) + 1 := by
      have h9 := hsum_eq
      rw [if_neg hodd] at h9
      exact h9
    have hrev := hsum_rev (fun j => (dSegU a j).length) (a / 2)
    omega

end Leaper

