import Mathlib.Tactic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Intervals
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Singmaster problem: core search and reduction.

A core is a nondecreasing list `c` of integers `≥ 2`. Writing `P = c.prod`,
`S = c.sum`, `k = c.length`, the full list obtained by padding with `n - k` ones
has sum `S + (n - k)` and product `P`, so it is a solution iff `n = P - S + k`.
Search: enumerate prefixes `q` (prod `p`, sum `s`, length `m`) and last pairs
`[x, y]`, `x ≤ y`, via `(p*x - 1)(p*y - 1) = p * T + 1` where `T = s + N - (m + 2)`.
-/

namespace Singmaster

/-- `s + N - (m + 2)`, the right-hand side value in the last-pair identity. -/
def Tval (N s m : ℕ) : ℕ := s + N - (m + 2)

/-- Lower bound for the next entry: last entry of `q`, or `2` for the empty prefix. -/
def loOf (q : List ℕ) : ℕ := q.getLast?.getD 2

/-- `p * lo * lo - (s + 2 * lo) + (m + 2) ≤ N`, rearranged without subtraction. -/
def minFinalLE (N p s m lo : ℕ) : Bool :=
  p * lo * lo + (m + 2) ≤ N + (s + 2 * lo)

/-- Necessary condition for `x` to be extendable: there is `y ≥ x` with
`y * (p * x - 1) = T + x`, in particular `x * (p * x - 1) ≤ T + x`. -/
def pairCondB (N p s m x : ℕ) : Bool :=
  decide (x * (p * x - 1) ≤ Tval N s m + x)

/-- The partner `y` computed from `x` by the identity. -/
def yOf (N p s m x : ℕ) : ℕ :=
  ((p * Tval N s m + 1) / (p * x - 1) + 1) / p

/-- Exact test for `x` (with its computed `y`) to close a core over prefix data. -/
def finCondB (N p s m x : ℕ) : Bool :=
  let M := p * Tval N s m + 1
  let d := p * x - 1
  (M % d == 0) && ((M / d + 1) % p == 0) && decide (x ≤ (M / d + 1) / p)

/-- Exclusive upper bound for `x`: from `x * (p * x - 1) ≤ T + x` and `p ≥ 1`
one gets `(x - 1) ^ 2 ≤ T + 1`, hence `x ≤ sqrt (T + 1) + 1`. -/
def hiB (N s m : ℕ) : ℕ := Nat.sqrt (Tval N s m + 1) + 2

/-- All completions `q ++ [x, y]` for prefix `q`. -/
def finishQ (N : ℕ) (q : List ℕ) : List (List ℕ) :=
  ((List.Ico (loOf q) (hiB N q.sum q.length)).filter
    (finCondB N q.prod q.sum q.length)).map
    (fun x => q ++ [x, yOf N q.prod q.sum q.length x])

/-- All one-step extensions `q ++ [x]` that can still be completed. -/
def nextPres (N : ℕ) (q : List ℕ) : List (List ℕ) :=
  ((List.Ico (loOf q) (hiB N q.sum q.length)).filter
    (pairCondB N q.prod q.sum q.length)).map (fun x => q ++ [x])

def nextLevel (N : ℕ) (pres : List (List ℕ)) : List (List ℕ) :=
  pres.flatMap (nextPres N)

def finishAll (N : ℕ) (pres : List (List ℕ)) : List (List ℕ) :=
  pres.flatMap (finishQ N)

/-- Prefixes reachable in exactly `d` extension steps from `[[]]`. -/
def levels (N d : ℕ) : List (List ℕ) :=
  (nextLevel N)^[d] [[]]

/-- Collect completions level by level, for `fuel` levels. -/
def coresAux : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | 0, _, _ => []
  | fuel + 1, N, pres => finishAll N pres ++ coresAux fuel N (nextLevel N pres)

/-- All cores for `N` found by the search (depth 30 is more than enough). -/
def coresOf (N : ℕ) : List (List ℕ) :=
  coresAux 30 N [[]]

example : coresOf 10 = [[2, 10], [4, 4]] := by decide +kernel

example : coresOf 444 = [[2, 444]] := by decide +kernel

-- `coresOf 6324` and `coresOf 27744` are not checked by a single kernel
-- `decide` here: the kernel re-expands shared prefixes and exceeds the
-- memory cap. The 27744 value is certified layer by layer in
-- `Singmaster_CertL`/`Cert1`..`Cert4`/`EnumGen` (see `Singmaster_Enum`).

section Completeness

open List

open List in
/-- A prefix is *good* if it is nondecreasing, all entries `≥ 2`, and its last
entry (or `2` if empty) is the search lower bound. -/
structure GoodPrefix (q : List ℕ) : Prop where
  sorted : q.Pairwise (· ≤ ·)
  ge2 : ∀ a ∈ q, 2 ≤ a

theorem loOf_mem {q : List ℕ} (hq : q ≠ []) : loOf q ∈ q := by
  rw [loOf, getLast?_eq_getLast_of_ne_nil hq]
  simp [getLast_mem hq]

theorem sorted_append {q : List ℕ} {x : ℕ}
    (hs : q.Pairwise (· ≤ ·)) (hx : ∀ a ∈ q, a ≤ x) :
    (q ++ [x]).Pairwise (· ≤ ·) := by
  rw [pairwise_append]
  refine ⟨hs, by simp, ?_⟩
  intro a ha b hb
  simp only [mem_singleton] at hb
  rw [hb]
  exact hx a ha

theorem sorted_append_pair {q : List ℕ} {x y : ℕ}
    (hs : q.Pairwise (· ≤ ·)) (hx1 : ∀ a ∈ q, a ≤ x) (hxy : x ≤ y) :
    (q ++ [x, y]).Pairwise (· ≤ ·) := by
  have h1 : (q ++ [x]).Pairwise (· ≤ ·) := sorted_append hs hx1
  have hx2 : ∀ a ∈ q ++ [x], a ≤ y := by
    intro a ha
    rw [mem_append] at ha
    rcases ha with ha | ha
    · exact le_trans (hx1 a ha) hxy
    · simp only [mem_singleton] at ha
      rw [ha]; exact hxy
  have := sorted_append h1 hx2
  simpa [append_assoc] using this

theorem forall_le_of_sorted_append {q : List ℕ} {x : ℕ}
    (hs : (q ++ [x]).Pairwise (· ≤ ·)) : ∀ a ∈ q, a ≤ x := by
  intro a ha
  rw [pairwise_append] at hs
  obtain ⟨-, -, h3⟩ := hs
  exact h3 a ha x (by simp)

theorem pairwise_take {q : List ℕ} (hs : q.Pairwise (· ≤ ·)) (t : List ℕ) (h : t <+ q) :
    t.Pairwise (· ≤ ·) :=
  hs.sublist h

theorem loOf_le_getElem {c : List ℕ} {k : Nat} (hk : k < c.length)
    (hs : c.Pairwise (· ≤ ·)) (hge : ∀ a ∈ c, 2 ≤ a) :
    loOf (c.take k) ≤ c[k]'hk := by
  rcases eq_or_ne (c.take k) [] with h0 | h0
  · have : loOf (c.take k) = 2 := by simp [loOf, h0]
    rw [this]
    exact hge _ (getElem_mem hk)
  · have h2 : loOf (c.take k) = (c.take k).getLast h0 := by
      simp [loOf, getLast?_eq_getLast_of_ne_nil h0]
    have hk0 : 0 < k := by
      by_contra hc
      have : k = 0 := by omega
      subst this
      simp at h0
    have hlen : (c.take k).length = k := by rw [length_take]; omega
    have hle := hs.rel_get_of_lt (a := ⟨k - 1, by omega⟩) (b := ⟨k, hk⟩) (by
      simp only [Fin.lt_def]; omega)
    have e1 : (c.take k).getLast h0 = c[k - 1]'(by omega) := by
      rw [getLast_eq_getElem]
      simp only [hlen, getElem_take]
    rw [h2, e1]
    exact hle

/-- `curVal N c = N` iff `c` is a core for `N` (padding equation). -/
def IsCoreSolution (N : ℕ) (c : List ℕ) : Prop :=
  c.length ≥ 2 ∧ c.prod + c.length = N + c.sum ∧ c.Pairwise (· ≤ ·) ∧
    ∀ a ∈ c, 2 ≤ a

theorem two_mul_length_le_sum_of_ge2 {q : List ℕ} (h : ∀ a ∈ q, 2 ≤ a) :
    2 * q.length ≤ q.sum := by
  induction q with
  | nil => simp
  | cons a t ih =>
    have ha : 2 ≤ a := h a (by simp)
    have ht : 2 * t.length ≤ t.sum := ih (fun b hb => h b (mem_cons_of_mem a hb))
    simp [length_cons, sum_cons]
    omega

theorem prod_pos_of_ge2 {q : List ℕ} (h : ∀ a ∈ q, 2 ≤ a) : 0 < q.prod := by
  induction q with
  | nil => simp
  | cons a t ih =>
    simp only [prod_cons]
    have ha : 2 ≤ a := h a (by simp)
    exact Nat.mul_pos (by omega) (ih (fun b hb => h b (mem_cons_of_mem a hb)))

theorem prod_append_pair {q : List ℕ} {x y : ℕ} :
    (q ++ [x, y]).prod = q.prod * x * y := by
  simp [prod_append, mul_assoc]

theorem sum_append_pair {q : List ℕ} {x y : ℕ} :
    (q ++ [x, y]).sum = q.sum + x + y := by
  simp [sum_append, Nat.add_assoc]

theorem length_append_pair {q : List ℕ} {x y : ℕ} :
    (q ++ [x, y]).length = q.length + 2 := by simp

theorem finCondB_eq_true_iff {N p s m x : ℕ} :
    finCondB N p s m x = true ↔
      (p * Tval N s m + 1) % (p * x - 1) = 0 ∧
      ((p * Tval N s m + 1) / (p * x - 1) + 1) % p = 0 ∧
      x ≤ yOf N p s m x := by
  simp only [finCondB, yOf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem finish_identity {N p s m x y : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hy0 : 0 < y)
    (h1 : (p * Tval N s m + 1) % (p * x - 1) = 0)
    (h2 : ((p * Tval N s m + 1) / (p * x - 1) + 1) % p = 0)
    (hy : y = ((p * Tval N s m + 1) / (p * x - 1) + 1) / p) :
    p * x * y = Tval N s m + x + y := by
  have hd : (p * x - 1) * ((p * Tval N s m + 1) / (p * x - 1)) =
      p * Tval N s m + 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)
  have hdiv : p * y = (p * Tval N s m + 1) / (p * x - 1) + 1 := by
    have hmod := Nat.div_add_mod ((p * Tval N s m + 1) / (p * x - 1) + 1) p
    rw [h2, Nat.add_zero] at hmod
    rw [← hy] at hmod
    exact hmod
  have h3 : (p * x - 1) * (p * y - 1) = p * Tval N s m + 1 := by
    have hsub : p * y - 1 = (p * Tval N s m + 1) / (p * x - 1) := by
      have h1'' : p * y = (p * y - 1) + 1 := by
        have : 0 < p * y := Nat.mul_pos hp hy0
        omega
      omega
    rw [hsub]
    exact hd
  obtain ⟨a, ha⟩ : ∃ a, p * x = a + 1 :=
    ⟨p * x - 1, by have : 0 < p * x := Nat.mul_pos hp hx; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, p * y = b + 1 :=
    ⟨p * y - 1, by have : 0 < p * y := Nat.mul_pos hp hy0; omega⟩
  have hax : p * x - 1 = a := by omega
  have hby : p * y - 1 = b := by omega
  rw [hax, hby] at h3
  have hpxy : p * x * y = Tval N s m + x + y := by
    have e1 : a * b + (a + 1) + (b + 1) = p * Tval N s m + 1 + ((a + 1) + (b + 1)) := by
      omega
    have e2 : (a + 1) * (b + 1) = p * p * (x * y) := by
      rw [← ha, ← hb]; ring
    have e3 : a * b + (a + 1) + (b + 1) = (a + 1) * (b + 1) + 1 := by ring
    rw [e3, e2] at e1
    have e4 : p * Tval N s m + 1 + ((a + 1) + (b + 1)) =
        p * (Tval N s m + x + y) + 1 := by
      have hx2 : p * x = a + 1 := ha
      have hy2 : p * y = b + 1 := hb
      have : p * (Tval N s m + x + y) = p * Tval N s m + (p * x + p * y) := by ring
      rw [this, hx2, hy2]
      omega
    rw [e4] at e1
    have hcancel : p * p * (x * y) = p * (Tval N s m + x + y) := by omega
    have hfinal : p * (p * x * y) = p * (Tval N s m + x + y) := by
      have hring : p * p * (x * y) = p * (p * x * y) := by ring
      rw [hring] at hcancel
      exact hcancel
    exact Nat.mul_left_cancel hp hfinal
  exact hpxy

theorem loOf_append_singleton (q : List ℕ) (x : ℕ) :
    loOf (q ++ [x]) = x := by
  have h : (q ++ [x]).getLast? = some x := by
    rw [getLast?_append_of_ne_nil q (l₂ := [x]) (by simp)]
    rfl
  simp [loOf, h]

theorem le_loOf_of_sorted {q : List ℕ} (hs : q.Pairwise (· ≤ ·)) :
    ∀ a ∈ q, a ≤ loOf q := by
  intro a ha
  rcases eq_or_ne q [] with rfl | hne
  · simp at ha
  · have h1 := hs.rel_getLast ha
    have h2 : loOf q = q.getLast hne := by
      simp [loOf, getLast?_eq_getLast_of_ne_nil hne]
    rw [h2]
    exact h1

theorem ge2_of_loOf_le {q : List ℕ} {x : ℕ} (hx : 2 ≤ loOf q) (hlo : loOf q ≤ x) :
    2 ≤ x := le_trans hx hlo

theorem loOf_ge2_of_nonempty {q : List ℕ} (hge : ∀ a ∈ q, 2 ≤ a) (hne : q ≠ []) :
    2 ≤ loOf q := hge _ (loOf_mem hne)

theorem loOf_ge2 (hge : ∀ a ∈ q, 2 ≤ a) : 2 ≤ loOf q := by
  rcases eq_or_ne q [] with rfl | hne
  · simp [loOf]
  · exact loOf_ge2_of_nonempty hge hne

theorem finishQ_sound {N : ℕ} (hN : 2 ≤ N) {q : List ℕ}
    (hq : ∀ a ∈ q, 2 ≤ a) (hs : q.Pairwise (· ≤ ·))
    {c : List ℕ} (hc : c ∈ finishQ N q) :
    IsCoreSolution N c ∧ (c.take q.length = q) ∧
      (∃ x y, c = q ++ [x, y] ∧ loOf q ≤ x ∧ x ≤ y) := by
  obtain ⟨x, hxmem, rfl⟩ := mem_map.mp hc
  rw [mem_filter] at hxmem
  obtain ⟨hIco, hfin⟩ := hxmem
  rw [List.Ico.mem] at hIco
  obtain ⟨hlo, -⟩ := hIco
  rw [finCondB_eq_true_iff] at hfin
  obtain ⟨h1, h2, hxy⟩ := hfin
  have hp : 0 < q.prod := prod_pos_of_ge2 hq
  have hlo2 : 2 ≤ loOf q := loOf_ge2 hq
  have hx2 : 2 ≤ x := le_trans hlo2 hlo
  have hy2 : 2 ≤ yOf N q.prod q.sum q.length x := le_trans hx2 hxy
  have hid := finish_identity (N := N) (p := q.prod) (s := q.sum) (m := q.length)
    (x := x) (y := yOf N q.prod q.sum q.length x) hp (by omega) (by omega) h1 h2 rfl
  have hcore : IsCoreSolution N (q ++ [x, yOf N q.prod q.sum q.length x]) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [length_append_pair]
    · rw [prod_append_pair, sum_append_pair, length_append_pair]
      have hsum2 : 2 * q.length ≤ q.sum := two_mul_length_le_sum_of_ge2 hq
      have hTdef : Tval N q.sum q.length = q.sum + N - (q.length + 2) := rfl
      have hid' : q.prod * x * yOf N q.prod q.sum q.length x =
          q.sum + N - (q.length + 2) + x + yOf N q.prod q.sum q.length x := by
        rw [hTdef] at hid; exact hid
      omega
    · exact sorted_append_pair hs (fun a ha => le_trans (le_loOf_of_sorted hs a ha) hlo) hxy
    · intro a ha
      rw [mem_append] at ha
      rcases ha with ha | ha
      · exact hq a ha
      · simp only [mem_cons, mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hx2
        · exact hy2
  refine ⟨hcore, ?_, x, yOf N q.prod q.sum q.length x, rfl, hlo, hxy⟩
  exact List.take_left

theorem prod_pos_of_good {q : List ℕ} (hq : GoodPrefix q) : 0 < q.prod :=
  prod_pos_of_ge2 hq.ge2

theorem loOf_ge2_of_good {q : List ℕ} (hq : GoodPrefix q) : 2 ≤ loOf q :=
  loOf_ge2 hq.ge2

theorem half_bound {p x T : ℕ} (hp : 1 ≤ p) (hx : 1 ≤ x)
    (h : x * (p * x - 1) ≤ T + x) : x < Nat.sqrt (T + 1) + 2 := by
  have h2 : (x - 1) * (x - 1) ≤ T + 1 := by
    obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    have hpa : a ≤ p * (a + 1) - 1 := by
      have h3 : p * (a + 1) ≥ a + 1 := by
        calc a + 1 = 1 * (a + 1) := by ring
          _ ≤ p * (a + 1) := Nat.mul_le_mul_right _ hp
      have h4 : 1 ≤ p * (a + 1) := Nat.mul_pos hp (by omega)
      omega
    have step1 : a * a ≤ a * (p * (a + 1) - 1) :=
      Nat.mul_le_mul_left a hpa
    have step2 : a * (p * (a + 1) - 1) ≤ (a + 1) * (p * (a + 1) - 1) := by
      apply Nat.mul_le_mul_right
      omega
    have hle1 : a * a ≤ (a + 1) * (p * (a + 1) - 1) := le_trans step1 step2
    have hle2 : (a + 1) * (p * (a + 1) - 1) ≤ T + (a + 1) := h
    have step3 : a * a + a ≤ (a + 1) * (p * (a + 1) - 1) := by
      have e : (a + 1) * (p * (a + 1) - 1) =
          a * (p * (a + 1) - 1) + (p * (a + 1) - 1) := by ring
      have hge2 : a ≤ p * (a + 1) - 1 := hpa
      have step : a * a ≤ a * (p * (a + 1) - 1) := step1
      omega
    have hfinal : a * a ≤ T + 1 := by
      have htmp : a * a + a ≤ T + (a + 1) := le_trans step3 hle2
      omega
    have hgoal : (a + 1 - 1) * (a + 1 - 1) ≤ T + 1 := by
      have : a + 1 - 1 = a := by simp
      rw [this]
      exact hfinal
    exact hgoal
  have h7 : x - 1 ≤ Nat.sqrt (T + 1) := Nat.le_sqrt.mpr h2
  omega

theorem finishQ_complete {N : ℕ} {q : List ℕ} (hq : GoodPrefix q)
    {x y : ℕ} (hlo : loOf q ≤ x) (hxy : x ≤ y)
    (hcore : IsCoreSolution N (q ++ [x, y]))
    (hqeq : (q ++ [x, y]).take (q.length + 2) = q ++ [x, y]) :
    (q ++ [x, y]) ∈ finishQ N q := by
  obtain ⟨-, hsum_eq, -, -⟩ := hcore
  rw [prod_append_pair, sum_append_pair, length_append_pair] at hsum_eq
  have hp : 0 < q.prod := prod_pos_of_good hq
  have hx2 : 2 ≤ x := le_trans (loOf_ge2_of_good hq) hlo
  have hy2 : 2 ≤ y := le_trans hx2 hxy
  -- identity: p*x*y = T + x + y, with T = Tval
  have hTdef : Tval N q.sum q.length = q.sum + N - (q.length + 2) := rfl
  have hsum2 : 2 * q.length ≤ q.sum := two_mul_length_le_sum_of_ge2 hq.ge2
  have hle : q.length + 2 ≤ q.sum + N := by
    have hcore1 : q.prod * x * y + (q.length + 2) = q.sum + N + x + y := by
      have htmp : N + (q.sum + x + y) = q.sum + N + x + y := by ring
      have hsum_eq2 : q.prod * x * y + (q.length + 2) =
          N + (q.sum + x + y) := hsum_eq
      omega
    have hle1 : q.length + 2 ≤ q.prod * x * y + (q.length + 2) := by
      have hnn : 0 ≤ q.prod * x * y := Nat.zero_le _
      omega
    have hge : x + y ≤ q.prod * x * y := by
      have hA : x * 2 ≤ x * y := Nat.mul_le_mul_left x hy2
      have hB : 2 * y ≤ x * y := by
        have htmp : y * 2 ≤ y * x := Nat.mul_le_mul_left y hx2
        have htmp2 : y * x = x * y := by ring
        have htmp3 : y * 2 = 2 * y := by ring
        omega
      have hC : x * y ≤ q.prod * (x * y) := Nat.le_mul_of_pos_left _ hp
      have hD : q.prod * x * y = q.prod * (x * y) := by ring
      have hA2 : 2 * x = x * 2 := by ring
      omega
    have hnn3 : 0 ≤ q.prod * x * y := Nat.zero_le _
    omega
  have hid : q.prod * x * y = Tval N q.sum q.length + x + y := by
    have hT2 : Tval N q.sum q.length + (q.length + 2) = q.sum + N := by
      have htmp : q.length + 2 ≤ q.sum + N := hle
      have hdef : Tval N q.sum q.length = q.sum + N - (q.length + 2) := hTdef
      have step : q.sum + N - (q.length + 2) + (q.length + 2) = q.sum + N := by
        have hle2 : q.length + 2 ≤ q.sum + N := htmp
        have hge : q.length + 2 ≤ q.sum + N := hle2
        omega
      rw [hdef]
      exact step
    have h1 : q.prod * x * y + (q.length + 2) = N + (q.sum + x + y) := hsum_eq
    have h2 : q.prod * x * y = Tval N q.sum q.length + x + y := by
      have htmp : q.prod * x * y + (q.length + 2) = q.sum + N + x + y := by
        omega
      have htmp2 : Tval N q.sum q.length + x + y + (q.length + 2) =
          q.sum + N + x + y := by omega
      omega
    exact h2
  -- Hence (px-1)(py-1) = p*T+1 in the form needed for finCondB.
  have hfact : (q.prod * x - 1) * (q.prod * y - 1) =
      q.prod * Tval N q.sum q.length + 1 := by
    obtain ⟨a, ha⟩ : ∃ a, q.prod * x = a + 1 :=
      ⟨q.prod * x - 1, by have : 0 < q.prod * x := Nat.mul_pos hp (by omega); omega⟩
    obtain ⟨b, hb⟩ : ∃ b, q.prod * y = b + 1 :=
      ⟨q.prod * y - 1, by have : 0 < q.prod * y := Nat.mul_pos hp (by omega); omega⟩
    have hax : q.prod * x - 1 = a := by omega
    have hby : q.prod * y - 1 = b := by omega
    rw [hax, hby]
    have e1 : a * b + (a + 1) + (b + 1) = (a + 1) * (b + 1) + 1 := by ring
    have e2 : (a + 1) * (b + 1) = q.prod * (q.prod * x * y) := by
      rw [← ha, ← hb]; ring
    have e3 : q.prod * (Tval N q.sum q.length + x + y) =
        q.prod * Tval N q.sum q.length + ((a + 1) + (b + 1)) := by
      have htmp : q.prod * (Tval N q.sum q.length + x + y) =
          q.prod * Tval N q.sum q.length + (q.prod * x + q.prod * y) := by ring
      rw [htmp, ha, hb]
    have hid2 : (a + 1) * (b + 1) =
        q.prod * Tval N q.sum q.length + ((a + 1) + (b + 1)) := by
      have h2 : (a + 1) * (b + 1) = q.prod * (q.prod * x * y) := e2
      have h3 : q.prod * (q.prod * x * y) =
          q.prod * (Tval N q.sum q.length + x + y) := by
        have htmp : q.prod * x * y = Tval N q.sum q.length + x + y := hid
        rw [htmp]
      rw [h2, h3, e3]
    have hgoal : a * b = q.prod * Tval N q.sum q.length + 1 := by
      have h5 : a * b + (a + 1) + (b + 1) =
          q.prod * Tval N q.sum q.length + ((a + 1) + (b + 1)) + 1 := by
        have h6 : a * b + (a + 1) + (b + 1) = (a + 1) * (b + 1) + 1 := e1
        omega
      omega
    exact hgoal
  have hpair : x * (q.prod * x - 1) ≤ Tval N q.sum q.length + x := by
    have h7 : y * (q.prod * x - 1) = Tval N q.sum q.length + x := by
      have h8 : q.prod * x * y - y = Tval N q.sum q.length + x := by
        have htmp : q.prod * x * y = Tval N q.sum q.length + x + y := hid
        omega
      have h9 : q.prod * x * y - y = y * (q.prod * x - 1) := by
        obtain ⟨a, ha⟩ : ∃ a, q.prod * x = a + 1 :=
          ⟨q.prod * x - 1, by have : 0 < q.prod * x := Nat.mul_pos hp (by omega); omega⟩
        have hax : q.prod * x - 1 = a := by omega
        have e1 : q.prod * x * y = (a + 1) * y := by
          have htmp : q.prod * x * y = (q.prod * x) * y := by ring
          rw [htmp, ha]
        have e2 : y * (q.prod * x - 1) = y * a := by rw [hax]
        have e3 : (a + 1) * y - y = y * a := by
          have htmp : (a + 1) * y = a * y + y := by ring
          have htmp2 : a * y = y * a := by ring
          omega
        rw [e1, e2]
        exact e3
      rw [h9] at h8
      exact h8
    calc x * (q.prod * x - 1) ≤ y * (q.prod * x - 1) :=
          Nat.mul_le_mul_right _ hxy
      _ = Tval N q.sum q.length + x := h7
  have hhi : x < hiB N q.sum q.length := by
    have := half_bound (p := q.prod) (x := x) (T := Tval N q.sum q.length)
      hp (by omega) hpair
    simpa [hiB] using this
  have hmemIco : x ∈ List.Ico (loOf q) (hiB N q.sum q.length) :=
    List.Ico.mem.mpr ⟨hlo, hhi⟩
  have hdiv_eq : (q.prod * Tval N q.sum q.length + 1) / (q.prod * x - 1) =
      q.prod * y - 1 := by
    have hfact' : (q.prod * x - 1) * (q.prod * y - 1) =
        q.prod * Tval N q.sum q.length + 1 := hfact
    have hpos : 0 < q.prod * x - 1 := by
      have hge2 : 2 ≤ q.prod * x := by
        calc (2 : ℕ) = 1 * 2 := by ring
          _ ≤ q.prod * x := Nat.mul_le_mul hp hx2
      omega
    have hdiv : ∀ a b c : ℕ, 0 < a → a * b = c → c / a = b := by
      intro a b c ha hab
      have h2 : c / a = a * b / a := by rw [hab]
      have h3 : a * b / a = b := Nat.mul_div_cancel_left b ha
      have hgoal : c / a = b := by omega
      exact hgoal
    exact hdiv (q.prod * x - 1) (q.prod * y - 1)
      (q.prod * Tval N q.sum q.length + 1) hpos hfact'
  have hyOf_eq : yOf N q.prod q.sum q.length x = y := by
    have e2 : q.prod * y - 1 + 1 = q.prod * y := by
      have : 0 < q.prod * y := Nat.mul_pos hp (by omega); omega
    simp only [yOf, hdiv_eq, e2]
    exact Nat.mul_div_cancel_left y hp
  have hfin_true : finCondB N q.prod q.sum q.length x = true := by
    have h1 : (q.prod * Tval N q.sum q.length + 1) % (q.prod * x - 1) = 0 := by
      have hdvd : (q.prod * x - 1) ∣ (q.prod * Tval N q.sum q.length + 1) := by
        rw [← hfact]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd hdvd
    have h2 : ((q.prod * Tval N q.sum q.length + 1) / (q.prod * x - 1) + 1) %
        q.prod = 0 := by
      rw [hdiv_eq]
      have e2 : q.prod * y - 1 + 1 = q.prod * y := by
        have : 0 < q.prod * y := Nat.mul_pos hp (by omega); omega
      rw [e2]
      exact Nat.mul_mod_right _ _
    have hle2 : x ≤ yOf N q.prod q.sum q.length x := by
      rw [hyOf_eq]; exact hxy
    exact finCondB_eq_true_iff.mpr ⟨h1, h2, hle2⟩
  refine mem_map.mpr ⟨x, mem_filter.mpr ⟨hmemIco, hfin_true⟩, ?_⟩
  rw [hyOf_eq]

theorem filter_ne_one_perm (l : List ℕ) :
    (l.filter (fun a => a != 1)) ++ (l.filter (fun a => a == 1)) ~ l := by
  induction l with
  | nil => simp
  | cons b t ih =>
    by_cases hb : b = 1
    · subst hb
      have h1 : (1 :: t).filter (fun a => a != 1) =
          t.filter (fun a => a != 1) := by simp
      have h2 : (1 :: t).filter (fun a => a == 1) =
          1 :: t.filter (fun a => a == 1) := by simp
      rw [h1, h2]
      have step1 : (t.filter (fun a => a != 1)) ++ (1 :: t.filter (fun a => a == 1)) ~
          1 :: ((t.filter (fun a => a != 1)) ++ (t.filter (fun a => a == 1))) := by
        calc (t.filter (fun a => a != 1)) ++ (1 :: t.filter (fun a => a == 1))
            = (t.filter (fun a => a != 1)) ++
                ([1] ++ (t.filter (fun a => a == 1))) := by simp
          _ ~ ([1] ++ (t.filter (fun a => a == 1))) ++
                (t.filter (fun a => a != 1)) := perm_append_comm
          _ ~ [1] ++ ((t.filter (fun a => a != 1)) ++
                (t.filter (fun a => a == 1))) := by
              have hh1 : ([1] ++ (t.filter (fun a => a == 1))) ++
                  (t.filter (fun a => a != 1)) ~
                  [1] ++ ((t.filter (fun a => a == 1)) ++
                    (t.filter (fun a => a != 1))) := by
                rw [List.append_assoc]
              have hh2 : [1] ++ ((t.filter (fun a => a == 1)) ++
                    (t.filter (fun a => a != 1))) ~
                  [1] ++ ((t.filter (fun a => a != 1)) ++
                    (t.filter (fun a => a == 1))) :=
                Perm.append_left [1] perm_append_comm
              exact hh1.trans hh2
          _ = 1 :: ((t.filter (fun a => a != 1)) ++
                (t.filter (fun a => a == 1))) := by simp
      exact step1.trans (Perm.cons 1 ih)
    · have h1 : (b :: t).filter (fun a => a != 1) =
          b :: t.filter (fun a => a != 1) := by simp [hb]
      have h2 : (b :: t).filter (fun a => a == 1) =
          t.filter (fun a => a == 1) := by simp [hb]
      rw [h1, h2, List.cons_append]
      exact Perm.cons b ih

theorem prod_filter_ne_one_mul (l : List ℕ) :
    (l.filter (fun a => a != 1)).prod * (l.filter (fun a => a == 1)).prod =
      l.prod := by
  induction l with
  | nil => simp
  | cons b t ih =>
    by_cases hb : b = 1
    · subst hb
      have h1 : (1 :: t).filter (fun a => a != 1) =
          t.filter (fun a => a != 1) := by simp
      have h2 : (1 :: t).filter (fun a => a == 1) =
          1 :: t.filter (fun a => a == 1) := by simp
      have hprod2 : (t.filter (fun a => a == 1)).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        rw [mem_filter] at hx
        simp at hx
        exact hx.2
      rw [h1, h2]
      simp only [prod_cons]
      rw [hprod2]
      simp [ih]
    · have h1 : (b :: t).filter (fun a => a != 1) =
          b :: t.filter (fun a => a != 1) := by simp [hb]
      have h2 : (b :: t).filter (fun a => a == 1) =
          t.filter (fun a => a == 1) := by simp [hb]
      rw [h1, h2]
      simp only [prod_cons]
      rw [mul_assoc, ih]

theorem sum_filter_ne_one_add (l : List ℕ) :
    (l.filter (fun a => a != 1)).sum + (l.filter (fun a => a == 1)).sum =
      l.sum := by
  have hperm := filter_ne_one_perm l
  have hsum : ((l.filter (fun a => a != 1)) ++ (l.filter (fun a => a == 1))).sum =
      l.sum := by
    exact List.Perm.sum_eq hperm
  rw [sum_append] at hsum
  exact hsum

theorem length_filter_ne_one_add (l : List ℕ) :
    (l.filter (fun a => a != 1)).length + (l.filter (fun a => a == 1)).length =
      l.length := by
  have hperm := filter_ne_one_perm l
  have hlen : ((l.filter (fun a => a != 1)) ++ (l.filter (fun a => a == 1))).length =
      l.length :=
    hperm.length_eq
  rw [length_append] at hlen
  exact hlen

theorem good_take {c : List ℕ} (hc : IsCoreSolution N c) {k : ℕ}
    (hk : k ≤ c.length) : GoodPrefix (c.take k) := by
  refine ⟨?_, ?_⟩
  · exact hc.2.2.1.sublist (List.take_sublist k c)
  · intro a ha
    exact hc.2.2.2 a (mem_of_mem_take ha)

theorem take_succ_eq {c : List ℕ} {k : ℕ} (hk : k < c.length) :
    c.take (k + 1) = c.take k ++ [c[k]'hk] :=
  List.take_succ_eq_append_getElem hk

theorem pair_mono {p x y T : ℕ} (hp : 1 ≤ p) (hx : 2 ≤ x) (hxy : x ≤ y)
    (h : y * (p * y - 1) ≤ T + y) : x * (p * x - 1) ≤ T + x := by
  have hmain : x * (p * x - 1) + (y - x) * (p * x - 1) ≤ y * (p * y - 1) := by
    have hstep : x * (p * x - 1) + (y - x) * (p * x - 1) = y * (p * x - 1) := by
      have hxy2 : y = x + (y - x) := by omega
      conv_rhs => rw [hxy2]
      ring
    have hle : y * (p * x - 1) ≤ y * (p * y - 1) := by
      apply Nat.mul_le_mul_left
      have htmp : p * x ≤ p * y := Nat.mul_le_mul_left p hxy
      omega
    omega
  have hge : (y - x) ≤ (y - x) * (p * x - 1) := by
    have hpx2 : 2 ≤ p * x := by
      have hstep : 1 * 2 ≤ p * x := Nat.mul_le_mul hp hx
      have htmp2 : (1 : ℕ) * 2 = 2 := by ring
      have hgoal : (2 : ℕ) ≤ p * x := by omega
      exact hgoal
    have h1 : 1 ≤ p * x - 1 := by omega
    calc y - x = (y - x) * 1 := by ring
      _ ≤ (y - x) * (p * x - 1) := Nat.mul_le_mul_left _ h1
  have hTx : T + y - (y - x) = T + x := by omega
  have hle2 : x * (p * x - 1) + (y - x) ≤ T + y := by
    have htmp : x * (p * x - 1) + (y - x) ≤
        x * (p * x - 1) + (y - x) * (p * x - 1) := by omega
    omega
  have hfinal : x * (p * x - 1) ≤ T + x := by omega
  exact hfinal

theorem prod_ge_two_of_mem {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x)
    (hne : l ≠ []) : 2 ≤ l.prod := by
  cases l with
  | nil => simp at hne
  | cons a t =>
    rw [prod_cons]
    have ha : 2 ≤ a := h a (by simp)
    have hpos : 0 < t.prod := prod_pos_of_ge2 (fun x hx => h x (by simp [hx]))
    calc (2 : ℕ) = 2 * 1 := by ring
      _ ≤ a * t.prod := Nat.mul_le_mul ha (by omega)

theorem mem_le_prod_ge2 {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x) {a : ℕ}
    (ha : a ∈ l) : a ≤ l.prod := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rw [prod_cons]
    have hb : 2 ≤ b := h b (by simp)
    have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => h x (by simp [hx])
    have hpos : 0 < t.prod := prod_pos_of_ge2 ht
    have hmem : a = b ∨ a ∈ t := by
      have htmp : a ∈ b :: t := ha
      simp at htmp
      exact htmp
    rcases hmem with hab | ha'
    · rw [hab]
      calc b = b * 1 := by ring
        _ ≤ b * t.prod := Nat.mul_le_mul_left b (by omega)
    · have hle : a ≤ t.prod := ih ht ha'
      calc a ≤ t.prod := hle
        _ = 1 * t.prod := by ring
        _ ≤ b * t.prod := Nat.mul_le_mul_right _ (by omega)

theorem sum_le_prod_ge2 {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x) : l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 2 ≤ a := h a (by simp)
    have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => h x (by simp [hx])
    have ih2 : t.sum ≤ t.prod := ih ht
    by_cases htne : t = []
    · subst htne; simp [prod_cons, sum_cons]
    · have hprod_ge2 : 2 ≤ t.prod := prod_ge_two_of_mem ht htne
      rw [prod_cons, sum_cons]
      nlinarith [ih2, ha, hprod_ge2]
theorem pow_two_le_prod_aux {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, List.length_cons, pow_succ]
    have ha : 2 ≤ a := h a (by simp)
    have ih2 := ih (fun x hx => h x (by simp [hx]))
    calc 2 ^ t.length * 2 ≤ t.prod * a := Nat.mul_le_mul ih2 ha
      _ = a * t.prod := by ring

/-- 改进的 sum/prod 界：`2^k * S ≤ 2k * P`. -/
theorem pow_mul_sum_bound (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) :
    2 ^ l.length * l.sum ≤ 2 * l.length * l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 2 ≤ a := h a (by simp)
    have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => h x (by simp [hx])
    have ih2 := ih ht
    have hpow : 2 ^ t.length ≤ t.prod := pow_two_le_prod_aux ht
    have hp : 0 < t.prod := prod_pos_of_ge2 ht
    rw [List.prod_cons, List.sum_cons, List.length_cons, pow_succ]
    nlinarith [Nat.mul_le_mul hpow (le_refl a), Nat.mul_le_mul ha (le_refl t.prod),
      ih2]

theorem four_mul_le_pow_two {k : ℕ} (hk : 5 ≤ k) : 4 * k ≤ 2 ^ k := by
  have hgen : ∀ j, 4 * (j + 5) ≤ 2 ^ (j + 5) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hge : 32 ≤ 2 ^ (j + 5) := by
        have h1 : (2 : ℕ) ^ 5 ≤ 2 ^ (j + 5) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : (2 : ℕ) ^ 5 = 32 := by norm_num
        rw [h2] at h1
        exact h1
      rw [show j + 1 + 5 = (j + 5) + 1 by ring, pow_succ]
      omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  exact hgen j

theorem core_length_le_31_of_eq {core : List ℕ} (hcore_ge2 : ∀ a ∈ core, 2 ≤ a)
    (hcore_eq : core.prod + core.length = 27744 + core.sum)
    (hcore_len_ge2 : 2 ≤ core.length) : core.length ≤ 31 := by
  by_contra hgt
  have hk : 15 ≤ core.length := by omega
  set A := 2 ^ core.length with hAdef
  have hP : A ≤ core.prod := pow_two_le_prod_aux hcore_ge2
  have haux : A * core.sum ≤ 2 * core.length * core.prod :=
    pow_mul_sum_bound core hcore_ge2
  have h4k : 4 * core.length ≤ A := four_mul_le_pow_two (by omega)
  have hdouble : 2 * (A * core.sum) ≤ A * core.prod := by
    have h1 : 2 * (2 * core.length * core.prod) = (4 * core.length) * core.prod := by ring
    have h2 : (4 * core.length) * core.prod ≤ A * core.prod :=
      Nat.mul_le_mul_right _ h4k
    omega
  have heq2 : 2 * (A * core.prod) + 2 * (A * core.length) =
      2 * (A * 27744) + 2 * (A * core.sum) := by
    have htmp := congrArg (fun x => 2 * A * x) hcore_eq
    have e1 : 2 * A * (core.prod + core.length) =
        2 * A * (27744 + core.sum) := htmp
    have e2 : 2 * A * (core.prod + core.length) =
        2 * (A * core.prod) + 2 * (A * core.length) := by ring
    have e3 : 2 * A * (27744 + core.sum) =
        2 * (A * 27744) + 2 * (A * core.sum) := by ring
    rw [e2, e3] at e1
    exact e1
  have hscale : A * 55488 = 2 * (A * 27744) := by ring
  have hak : 1 ≤ A * core.length := by
    have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
    have hh : 1 * 1 ≤ A * core.length := Nat.mul_le_mul hA1 (by omega)
    simpa using hh
  have hAk : 2 * core.length ≤ A := by omega
  have hsub : A * core.prod + A * core.length ≤
      A * 27744 + 2 * core.length * core.prod := by
    have e1 : A * (core.prod + core.length) = A * (27744 + core.sum) := by
      rw [hcore_eq]
    have e2 : A * (core.prod + core.length) =
        A * core.prod + A * core.length := by ring
    have e3 : A * (27744 + core.sum) = A * 27744 + A * core.sum := by ring
    rw [e2, e3] at e1
    omega
  have hfactor : (A - 2 * core.length) * core.prod ≤ A * (27744 - core.length) := by
    have hAleP : A ≤ core.prod := hP
    have htmp : A * core.prod + A * core.length ≤
        A * 27744 + 2 * core.length * core.prod := hsub
    have htmp2 : (A - 2 * core.length) * core.prod =
        A * core.prod - 2 * core.length * core.prod := by
      rw [Nat.sub_mul]
    have htmp3 : A * (27744 - core.length) = A * 27744 - A * core.length := by
      rw [Nat.mul_sub]
    omega
  have hsumle : core.sum ≤ core.prod := sum_le_prod_ge2 hcore_ge2
  have hP2 : (A - 2 * core.length) * A ≤ (A - 2 * core.length) * core.prod :=
    Nat.mul_le_mul_left _ hP
  have hfin : (A - 2 * core.length) * A ≤ A * (27744 - core.length) :=
    le_trans hP2 hfactor
  have hfin2 : (A - 2 * core.length) * A ≤ A * (27744 - core.length) := hfin
  have hApos : 0 < A := by
    have htmp : 0 < 2 ^ core.length := Nat.pow_pos (by norm_num)
    rw [hAdef]
    exact htmp
  have hfin3 : (A - 2 * core.length) * A ≤ (27744 - core.length) * A := by
    rw [Nat.mul_comm A (27744 - core.length)] at hfin2
    exact hfin2
  have hle2 : A - 2 * core.length ≤ 27744 - core.length :=
    Nat.le_of_mul_le_mul_right hfin3 hApos
  have hpow32768 : 32768 ≤ A := by
    rw [hAdef]
    have htmp : (2 : ℕ) ^ 15 ≤ 2 ^ core.length :=
      Nat.pow_le_pow_right (by norm_num) hk
    have h2 : (2 : ℕ) ^ 15 = 32768 := by norm_num
    rw [h2] at htmp
    exact htmp
  have hpowgt : 27744 + core.length < 2 ^ core.length := by
    have hgen : ∀ j, 27744 + (j + 15) < 2 ^ (j + 15) := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        have hge : 27745 + (j + 15) ≤ 2 ^ (j + 15) := by omega
        rw [show j + 1 + 15 = (j + 15) + 1 by ring, pow_succ]
        omega
    obtain ⟨j, hj⟩ : ∃ j, core.length = j + 15 := ⟨core.length - 15, by omega⟩
    rw [hj]
    exact hgen j
  rw [← hAdef] at hpowgt
  omega


theorem nextPres_complete {N : ℕ} (hN : 2 ≤ N) {q : List ℕ} (hq : GoodPrefix q)
    {c : List ℕ} (hc : IsCoreSolution N c) {k : ℕ}
    (hk2 : k + 2 ≤ c.length) (hk1 : k < c.length) (htake : c.take k = q)
    (hnext : c.take (k + 1) = q ++ [c[k]'hk1]) :
    c.take (k + 1) ∈ nextPres N q := by
  have hge_lo : loOf q ≤ c[k]'hk1 := by
    rw [← htake]
    exact loOf_le_getElem hk1 hc.2.2.1 hc.2.2.2
  have hx2 : 2 ≤ c[k]'hk1 := hc.2.2.2 _ (getElem_mem hk1)
  have hpair : c[k]'hk1 * (q.prod * c[k]'hk1 - 1) ≤
      Tval N q.sum q.length + c[k]'hk1 := by
    obtain ⟨hlen2ge, hsum_eq, hsorted, hge2all⟩ := hc
    have hprod_eq : c.prod = q.prod * (c.drop k).prod := by
      conv_lhs => rw [← List.take_append_drop k c]
      rw [htake, prod_append]
    have hsum_eq2 : c.sum = q.sum + (c.drop k).sum := by
      conv_lhs => rw [← List.take_append_drop k c]
      rw [htake, sum_append]
    have hlen_eq : c.length = q.length + (c.drop k).length := by
      conv_lhs => rw [← List.take_append_drop k c]
      rw [htake, length_append]
    have hcore : q.prod * (c.drop k).prod + (q.length + (c.drop k).length) =
        N + (q.sum + (c.drop k).sum) := by
      have htmp1 : c.prod + c.length = N + c.sum := hsum_eq
      rw [hprod_eq, hlen_eq, hsum_eq2] at htmp1
      exact htmp1
    have hdrop_eq : c.drop k = c[k]'hk1 :: c.drop (k + 1) :=
      List.drop_eq_getElem_cons hk1
    have hge_tail : ∀ a ∈ c.drop (k + 1), 2 ≤ a := by
      intro a ha
      exact hge2all a (List.mem_of_mem_drop ha)
    have htail_ne : c.drop (k + 1) ≠ [] := by
      intro hnil
      have hlen1 : (c.drop (k + 1)).length = 0 := by rw [hnil]; simp
      have hlen2 : (c.drop (k + 1)).length = c.length - (k + 1) :=
        List.length_drop
      omega
    have hr : 1 ≤ (c.drop (k + 1)).length := by
      have hlen2 : (c.drop (k + 1)).length = c.length - (k + 1) :=
        List.length_drop
      omega
    have hprod_tail : (c.drop k).prod = c[k]'hk1 * (c.drop (k + 1)).prod := by
      rw [hdrop_eq, prod_cons]
    have hsum_tail : (c.drop k).sum = c[k]'hk1 + (c.drop (k + 1)).sum := by
      rw [hdrop_eq, sum_cons]
    have hlen_tail : (c.drop k).length = (c.drop (k + 1)).length + 1 := by
      rw [hdrop_eq, length_cons]
    have hPt_ge2 : 2 ≤ (c.drop (k + 1)).prod :=
      prod_ge_two_of_mem hge_tail htail_ne
    have hSt_le : (c.drop (k + 1)).sum ≤ (c.drop (k + 1)).prod :=
      sum_le_prod_ge2 hge_tail
    have hx_le_Pt : c[k]'hk1 ≤ (c.drop (k + 1)).prod := by
      have hk1' : k + 1 < c.length := by omega
      have hhead_ge : c[k]'hk1 ≤ c[k + 1]'hk1' := by
        have hrel := hsorted.rel_get_of_lt (a := ⟨k, hk1⟩)
          (b := ⟨k + 1, hk1'⟩) (by simp only [Fin.lt_def]; omega)
        exact hrel
      have hhead_mem : c[k + 1]'hk1' ∈ c.drop (k + 1) := by
        have htmp : c.drop (k + 1) = c[k + 1]'hk1' :: c.drop (k + 1 + 1) :=
          List.drop_eq_getElem_cons hk1'
        rw [htmp]
        exact List.mem_cons_self
      have hle2 : c[k + 1]'hk1' ≤ (c.drop (k + 1)).prod :=
        mem_le_prod_ge2 hge_tail hhead_mem
      omega
    have hkey : c[k]'hk1 * (q.prod * c[k]'hk1 - 1) + (q.length + 2) +
        (c.drop (k + 1)).sum ≤
        q.prod * c[k]'hk1 * (c.drop (k + 1)).prod +
          (q.length + 1 + (c.drop (k + 1)).length) := by
      obtain ⟨d, hd⟩ : ∃ d, (c.drop (k + 1)).prod = c[k]'hk1 + d :=
        ⟨(c.drop (k + 1)).prod - c[k]'hk1, by omega⟩
      have hP : 1 ≤ q.prod := prod_pos_of_good hq
      obtain ⟨a, ha⟩ : ∃ a, q.prod * c[k]'hk1 = a + 1 :=
        ⟨q.prod * c[k]'hk1 - 1, by
          have htmp : 2 ≤ q.prod * c[k]'hk1 := by
            calc (2 : ℕ) = 1 * 2 := by ring
              _ ≤ q.prod * c[k]'hk1 := Nat.mul_le_mul hP hx2
          omega⟩
      have hax : q.prod * c[k]'hk1 - 1 = a := by omega
      have ha1 : 1 ≤ a := by
        have htmp : 2 ≤ q.prod * c[k]'hk1 := by
          calc (2 : ℕ) = 1 * 2 := by ring
            _ ≤ q.prod * c[k]'hk1 := Nat.mul_le_mul hP hx2
        omega
      rw [hax, hd]
      nlinarith [hSt_le, hr, hx2, ha1, Nat.zero_le (c[k]'hk1 * d),
        Nat.zero_le (a * d), hx_le_Pt]
    have hcore2 : q.prod * c[k]'hk1 * (c.drop (k + 1)).prod +
        (q.length + 1 + (c.drop (k + 1)).length) =
        N + (q.sum + c[k]'hk1 + (c.drop (k + 1)).sum) := by
      have htmp := hcore
      rw [hprod_tail, hsum_tail, hlen_tail] at htmp
      have he : q.prod * (c[k]'hk1 * (c.drop (k + 1)).prod) =
          q.prod * c[k]'hk1 * (c.drop (k + 1)).prod := by ring
      omega
    have hT : Tval N q.sum q.length + (q.length + 2) = q.sum + N := by
      have hdef : Tval N q.sum q.length = q.sum + N - (q.length + 2) := rfl
      have hsum2 : 2 * q.length ≤ q.sum := two_mul_length_le_sum_of_ge2 hq.ge2
      have hle : q.length + 2 ≤ q.sum + N := by omega
      rw [hdef]
      omega
    have hfinal : c[k]'hk1 * (q.prod * c[k]'hk1 - 1) + (q.length + 2) ≤
        q.sum + N + c[k]'hk1 := by omega
    omega
  set x := c[k]'hk1 with hx_def
  have hhi : x < hiB N q.sum q.length := by
    have htmp := half_bound (p := q.prod) (x := x)
      (T := Tval N q.sum q.length) (by exact prod_pos_of_good hq)
      (by omega) hpair
    simpa [hiB] using htmp
  have hmemIco : x ∈ List.Ico (loOf q) (hiB N q.sum q.length) :=
    List.Ico.mem.mpr ⟨hge_lo, hhi⟩
  have hfilter : pairCondB N q.prod q.sum q.length x = true := by
    have htmp : x * (q.prod * x - 1) ≤
        Tval N q.sum q.length + x := hpair
    simp [pairCondB, htmp]
  refine mem_map.mpr ⟨x, mem_filter.mpr ⟨hmemIco, hfilter⟩, ?_⟩
  rw [hnext]

theorem good_append_of_take {c : List ℕ} (hc : IsCoreSolution N c) {k : ℕ}
    (hk : k < c.length) : GoodPrefix (c.take (k + 1)) :=
  good_take hc (by omega)

theorem levels_mem {N : ℕ} (hN : 2 ≤ N) {c : List ℕ} (hc : IsCoreSolution N c)
    {d : ℕ} (hd : d + 2 ≤ c.length) :
    c.take d ∈ levels N d := by
  induction d generalizing c with
  | zero => simp [levels]
  | succ d ih =>
    have hk1 : d < c.length := by omega
    have hk2 : d + 2 ≤ c.length := by omega
    have ih' := ih hc hk2
    have hgood : GoodPrefix (c.take d) := good_take hc (by omega)
    have hnext_eq : c.take (d + 1) = c.take d ++ [c[d]'hk1] :=
      List.take_succ_eq_append_getElem hk1
    have hmem : c.take (d + 1) ∈ nextPres N (c.take d) :=
      nextPres_complete hN hgood hc hk2 hk1 rfl hnext_eq
    have hlevel_succ : levels N (d + 1) = nextLevel N (levels N d) := by
      simp only [levels]
      rw [Function.iterate_succ_apply']
    rw [hlevel_succ]
    exact List.mem_flatMap.mpr ⟨c.take d, ih', hmem⟩

theorem coresAux_complete {N : ℕ} (hN : 2 ≤ N) {c : List ℕ}
    (hc : IsCoreSolution N c) :
    ∀ (fuel : ℕ) (pres : List (List ℕ)) (d : ℕ),
      pres = levels N d → d + 2 ≤ c.length →
      fuel = c.length - 1 - d →
      c ∈ coresAux fuel N pres := by
  intro fuel
  induction fuel with
  | zero =>
    intro pres d hpres hd hdfuel
    have hclen : 2 ≤ c.length := hc.1
    omega
  | succ fuel ih =>
    intro pres d hpres hd hdfuel
    have hclen : 2 ≤ c.length := hc.1
    have hgood : GoodPrefix (c.take d) := good_take hc (by omega)
    have hk1 : d < c.length := by omega
    by_cases hlast : d + 2 = c.length
    · -- last pair level: finishAll at this level contains c
      have hk1' : d + 1 < c.length := by omega
      have hsplit : c = c.take d ++ [c[d]'hk1, c[d + 1]'hk1'] := by
        have e1 : c.take (d + 2) = c := List.take_of_length_le (by omega)
        have es1 : c.take (d + 1) = c.take d ++ [c[d]'hk1] :=
          List.take_succ_eq_append_getElem hk1
        have es2 : c.take (d + 2) = c.take (d + 1) ++ [c[d + 1]'hk1'] := by
          have htmp : d + 1 + 1 = d + 2 := by omega
          rw [← htmp]
          exact List.take_succ_eq_append_getElem hk1'
        rw [es2, es1] at e1
        simp only [List.append_assoc] at e1
        exact e1.symm
      have hxy : c[d]'hk1 ≤ c[d + 1]'hk1' := by
        have hrel := hc.2.2.1.rel_get_of_lt (a := ⟨d, hk1⟩)
          (b := ⟨d + 1, hk1'⟩) (by simp only [Fin.lt_def]; omega)
        exact hrel
      have hlo : loOf (c.take d) ≤ c[d]'hk1 :=
        loOf_le_getElem hk1 hc.2.2.1 hc.2.2.2
      have hcore2 : IsCoreSolution N (c.take d ++ [c[d]'hk1, c[d + 1]'hk1']) := by
        rw [← hsplit]
        exact hc
      have hqeq : (c.take d ++ [c[d]'hk1, c[d + 1]'hk1']).take
          ((c.take d).length + 2) =
          c.take d ++ [c[d]'hk1, c[d + 1]'hk1'] := by
        have hlen2 : (c.take d).length = d := by
          rw [List.length_take]; omega
        rw [hlen2]
        have htmp : (c.take d ++ [c[d]'hk1, c[d + 1]'hk1']).length = d + 2 := by
          simp [length_append]
          omega
        exact List.take_of_length_le (by omega)
      have hfin : c.take d ++ [c[d]'hk1, c[d + 1]'hk1'] ∈
          finishQ N (c.take d) :=
        finishQ_complete hgood hlo hxy hcore2 hqeq
      have hmem_level : c.take d ∈ levels N d := levels_mem hN hc hd
      simp only [coresAux]
      rw [hpres]
      have hfin2 : c.take d ++ [c[d]'hk1, c[d + 1]'hk1'] ∈
          finishAll N (levels N d) := by
        exact List.mem_flatMap.mpr ⟨c.take d, hmem_level, hfin⟩
      have hfin3 : c ∈ finishAll N (levels N d) := by
        have htmp : c.take d ++ [c[d]'hk1, c[d + 1]'hk1'] ∈
            finishAll N (levels N d) := hfin2
        have htmp2 : (c.take d ++ [c[d]'hk1, c[d + 1]'hk1'] : List ℕ) = c :=
          hsplit.symm
        rw [htmp2] at htmp
        exact htmp
      exact List.mem_append_left _ hfin3
    · -- step deeper: use ih at d+1 with fuel (since fuel+1 = len-1-d,
      -- fuel = len-1-(d+1))
      have hd1 : d + 1 + 2 ≤ c.length := by omega
      have hsucc : levels N (d + 1) = nextLevel N (levels N d) := by
        simp only [levels]
        rw [Function.iterate_succ_apply']
      have hstep : c ∈ coresAux fuel N (levels N (d + 1)) :=
        ih (levels N (d + 1)) (d + 1) rfl hd1 (by omega)
      simp only [coresAux]
      rw [hpres, ← hsucc]
      exact List.mem_append_right _ hstep

theorem coresAux_mono_step {N : ℕ} {c : List ℕ} :
    ∀ (fuel : ℕ) (pres : List (List ℕ)),
    c ∈ coresAux fuel N pres → c ∈ coresAux (fuel + 1) N pres := by
  intro fuel
  induction fuel with
  | zero =>
    intro pres h
    simp [coresAux] at h
  | succ fuel ih =>
    intro pres h
    simp only [coresAux] at h ⊢
    rcases List.mem_append.mp h with h1 | h1
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (ih (nextLevel N pres) h1)

theorem coresAux_mono {N : ℕ} {c : List ℕ} {pres : List (List ℕ)}
    {f1 f2 : ℕ} (h : c ∈ coresAux f1 N pres) (hge : f1 ≤ f2) :
    c ∈ coresAux f2 N pres := by
  induction hge with
  | refl => exact h
  | step _ ih =>
    exact coresAux_mono_step  _ _ ih

theorem coresOf_complete {N : ℕ} (hN : 2 ≤ N) {c : List ℕ}
    (hc : IsCoreSolution N c) (h30 : c.length ≤ 31) :
    c ∈ coresOf N := by
  have hclen : 2 ≤ c.length := hc.1
  have hmem : c ∈ coresAux (c.length - 1) N (levels N 0) :=
    coresAux_complete hN hc (c.length - 1) (levels N 0) 0 rfl (by omega) (by simp)
  have hge : c.length - 1 ≤ 30 := by omega
  have hmem30 : c ∈ coresAux 30 N (levels N 0) :=
    coresAux_mono hmem hge
  have hlevel0 : levels N 0 = [[]] := by simp [levels]
  rw [hlevel0] at hmem30
  exact hmem30

end Completeness

end Singmaster
