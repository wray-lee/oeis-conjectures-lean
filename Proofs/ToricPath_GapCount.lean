import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Counting increasing tuples with a prescribed gap between two entries.

For `i < j` and `1 ≤ d ≤ n`, the number of strictly monotone `v : Fin k → Fin n`
with `(v j).1 = (v i).1 + d` is `C(d-1, j-i-1) * C(n-d, k-(j-i))`: the inner
entries, shifted by `v i`, form a `(j-i-1)`-subset of `{1, ..., d-1}`, and the
outer entries, with the upper block shifted down by `d`, form a
`(k-(j-i))`-subset of `{0, ..., n-d-1}`. -/

namespace ToricPromotionPath

open Finset

variable {k n : ℕ}

/-- The inner entries of a tuple `u`, shifted down by the left endpoint `u i`. -/
def gapInner (i j : Fin k) (u : Fin k → ℕ) (t : Fin (j.val - i.val - 1)) : ℕ :=
  u ⟨i.val + 1 + t.val, by have h1 := t.isLt; have h2 := j.isLt; omega⟩ - u i

/-- The outer entries of `u`: those at indices `≤ i`, and those at indices `> j`
shifted down by `d`. -/
def gapOuter (i j : Fin k) (d : ℕ) (u : Fin k → ℕ) (t : Fin (k - (j.val - i.val))) : ℕ :=
  if t.val ≤ i.val then u ⟨t.val, by have h1 := t.isLt; omega⟩
  else u ⟨t.val + (j.val - i.val), by have h1 := t.isLt; have h2 := j.isLt; omega⟩ - d

/-- Reconstruct a tuple from its inner part `s` and outer part `t`. -/
def gapRecon (i j : Fin k) (d : ℕ) (s : Fin (j.val - i.val - 1) → ℕ)
    (t : Fin (k - (j.val - i.val)) → ℕ) (c : Fin k) : ℕ :=
  if h1 : c.val ≤ i.val then
    t ⟨c.val, by have a1 := c.isLt; have b1 := j.isLt; have c1 := i.isLt; omega⟩
  else if h2 : c.val < j.val then
    t ⟨i.val, by have a1 := i.isLt; have b1 := j.isLt; omega⟩ +
      s ⟨c.val - (i.val + 1), by have a1 := c.isLt; omega⟩
  else if h3 : c.val = j.val then
    t ⟨i.val, by have a1 := i.isLt; have b1 := j.isLt; omega⟩ + d
  else
    t ⟨c.val - (j.val - i.val), by have a1 := c.isLt; omega⟩ + d

theorem gapInner_strictMono {i j : Fin k} {u : Fin k → ℕ}
    (hu : StrictMono u) : StrictMono (gapInner i j u) := by
  intro a b hab
  have habv : a.val < b.val := Fin.lt_def.mp hab
  have h1 := hu (Fin.lt_def.mpr (show i.val + 1 + a.val < i.val + 1 + b.val by omega) :
    (⟨i.val + 1 + a.val, by have h1 := a.isLt; have h2 := j.isLt; omega⟩ : Fin k) <
      ⟨i.val + 1 + b.val, by have h1 := b.isLt; have h2 := j.isLt; omega⟩)
  have hui : u i < u ⟨i.val + 1 + a.val, by have h1 := a.isLt; have h2 := j.isLt; omega⟩ :=
    hu (Fin.lt_def.mpr (show i.val < i.val + 1 + a.val by omega) :
      i < ⟨i.val + 1 + a.val, by have h1 := a.isLt; have h2 := j.isLt; omega⟩)
  unfold gapInner
  omega

theorem gapOuter_strictMono {i j : Fin k} (hij : i.val < j.val) {d : ℕ} {u : Fin k → ℕ}
    (hu : StrictMono u) (hgap : u j = u i + d) : StrictMono (gapOuter i j d u) := by
  intro a b hab
  have habv : a.val < b.val := Fin.lt_def.mp hab
  unfold gapOuter
  by_cases ha : a.val ≤ i.val <;> by_cases hb : b.val ≤ i.val
  · rw [if_pos ha, if_pos hb]
    exact hu (Fin.lt_def.mpr habv)
  · rw [if_pos ha, if_neg hb]
    have h1 : u ⟨a.val, by have h1 := a.isLt; omega⟩ ≤ u i :=
      hu.monotone (show (⟨a.val, by have h1 := a.isLt; omega⟩ : Fin k).val ≤ i.val from ha)
    have h2 : u j < u ⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩ :=
      hu (Fin.lt_def.mpr (show j.val < b.val + (j.val - i.val) by omega) :
        j < ⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩)
    have h2' : u (⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩ : Fin k) - d ≤
        u ⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩ - d := le_rfl
    have h3 : u i + d < u ⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩ := by
      rw [← hgap]; exact h2
    have h4 : u ⟨a.val, by have h1 := a.isLt; omega⟩ - d ≤ u i := by omega
    omega
  · exfalso; omega
  · rw [if_neg ha, if_neg hb]
    have h2 := hu (Fin.lt_def.mpr
      (show a.val + (j.val - i.val) < b.val + (j.val - i.val) by omega) :
      (⟨a.val + (j.val - i.val), by have h1 := a.isLt; have h2 := j.isLt; omega⟩ : Fin k) <
        ⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩)
    have hlt : u ⟨a.val + (j.val - i.val), by have h1 := a.isLt; have h2 := j.isLt; omega⟩ - d <
        u ⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩ - d := by
      have htle : u ⟨a.val + (j.val - i.val), by have h1 := a.isLt; have h2 := j.isLt; omega⟩ ≤
          u ⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩ := le_of_lt h2
      have hge : u j ≤ u ⟨b.val + (j.val - i.val), by have h1 := b.isLt; have h2 := j.isLt; omega⟩ :=
        hu.monotone (show j.val ≤ b.val + (j.val - i.val) by omega)
      have hgap' : u j = u i + d := hgap
      have huj : u j ≤ u ⟨a.val + (j.val - i.val), by have h1 := a.isLt; have h2 := j.isLt; omega⟩ :=
        hu.monotone (show j.val ≤ a.val + (j.val - i.val) by omega)
      omega
    omega

theorem gapRecon_of_le {i j : Fin k} {d : ℕ} {s : Fin (j.val - i.val - 1) → ℕ}
    {t : Fin (k - (j.val - i.val)) → ℕ} (c : Fin k) (hc : c.val ≤ i.val) :
    ∃ tc : Fin (k - (j.val - i.val)), tc.val = c.val ∧ gapRecon i j d s t c = t tc := by
  unfold gapRecon
  rw [dif_pos hc]
  exact ⟨_, rfl, rfl⟩

theorem gapRecon_of_inner {i j : Fin k} {d : ℕ} {s : Fin (j.val - i.val - 1) → ℕ}
    {t : Fin (k - (j.val - i.val)) → ℕ} (c : Fin k) (h1 : i.val < c.val) (h2 : c.val < j.val) :
    ∃ tc : Fin (k - (j.val - i.val)), tc.val = i.val ∧
      ∃ sc : Fin (j.val - i.val - 1), sc.val = c.val - (i.val + 1) ∧
        gapRecon i j d s t c = t tc + s sc := by
  unfold gapRecon
  rw [dif_neg (by omega), dif_pos h2]
  exact ⟨_, rfl, _, rfl, rfl⟩

theorem gapRecon_of_eq {i j : Fin k} (hij : i.val < j.val) {d : ℕ}
    {s : Fin (j.val - i.val - 1) → ℕ}
    {t : Fin (k - (j.val - i.val)) → ℕ} (c : Fin k) (hc : c.val = j.val) :
    ∃ tc : Fin (k - (j.val - i.val)), tc.val = i.val ∧ gapRecon i j d s t c = t tc + d := by
  unfold gapRecon
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos hc]
  exact ⟨_, rfl, rfl⟩

theorem gapRecon_of_gt {i j : Fin k} (hij : i.val < j.val) {d : ℕ}
    {s : Fin (j.val - i.val - 1) → ℕ}
    {t : Fin (k - (j.val - i.val)) → ℕ} (c : Fin k) (hc : j.val < c.val) :
    ∃ tc : Fin (k - (j.val - i.val)), tc.val = c.val - (j.val - i.val) ∧
      gapRecon i j d s t c = t tc + d := by
  unfold gapRecon
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  exact ⟨_, rfl, rfl⟩

theorem gapRecon_strictMono {i j : Fin k} (hij : i.val < j.val) {d : ℕ} (hd : 1 ≤ d)
    {s : Fin (j.val - i.val - 1) → ℕ} {t : Fin (k - (j.val - i.val)) → ℕ}
    (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : ∀ x, 0 < s x) (hsd : ∀ x, s x < d) : StrictMono (gapRecon i j d s t) := by
  intro a b hab
  have habv : a.val < b.val := Fin.lt_def.mp hab
  by_cases ha1 : a.val ≤ i.val
  · by_cases hb1 : b.val ≤ i.val
    · obtain ⟨ta, hta, hfa⟩ := gapRecon_of_le (i := i) (j := j) a ha1
      obtain ⟨tb, htb, hfb⟩ := gapRecon_of_le (i := i) (j := j) b hb1
      rw [hfa, hfb]
      exact ht (Fin.lt_def.mpr (show ta.val < tb.val by omega))
    · by_cases hb2 : b.val < j.val
      · obtain ⟨ta, hta, hfa⟩ := gapRecon_of_le (i := i) (j := j) a ha1
        obtain ⟨tb, htb, sb, hsb, hfb⟩ := gapRecon_of_inner (i := i) (j := j) b (by omega) hb2
        rw [hfa, hfb]
        have h1 : t ta ≤ t tb := ht.monotone (show ta.val ≤ tb.val by omega)
        have h2 : 0 < s sb := hs0 sb
        omega
      · by_cases hb3 : b.val = j.val
        · obtain ⟨ta, hta, hfa⟩ := gapRecon_of_le (i := i) (j := j) a ha1
          obtain ⟨tb, htb, hfb⟩ := gapRecon_of_eq (i := i) hij b hb3
          rw [hfa, hfb]
          have h1 : t ta ≤ t tb := ht.monotone (show ta.val ≤ tb.val by omega)
          omega
        · obtain ⟨ta, hta, hfa⟩ := gapRecon_of_le (i := i) (j := j) a ha1
          obtain ⟨tb, htb, hfb⟩ := gapRecon_of_gt (i := i) hij b (by omega)
          rw [hfa, hfb]
          have h1 : t ta ≤ t tb := ht.monotone (show ta.val ≤ tb.val by omega)
          omega
  · by_cases ha2 : a.val < j.val
    · by_cases hb1 : b.val ≤ i.val
      · exfalso; omega
      · by_cases hb2 : b.val < j.val
        · obtain ⟨ta, hta, sa, hsa, hfa⟩ := gapRecon_of_inner (i := i) (j := j) a (by omega) ha2
          obtain ⟨tb, htb, sb, hsb, hfb⟩ := gapRecon_of_inner (i := i) (j := j) b (by omega) hb2
          have e : ta = tb := Fin.ext (by omega)
          subst e
          rw [hfa, hfb]
          have h1 : s sa < s sb := hs (Fin.lt_def.mpr (show sa.val < sb.val by omega))
          omega
        · by_cases hb3 : b.val = j.val
          · obtain ⟨ta, hta, sa, hsa, hfa⟩ := gapRecon_of_inner (i := i) (j := j) a (by omega) ha2
            obtain ⟨tb, htb, hfb⟩ := gapRecon_of_eq (i := i) hij b hb3
            have e : ta = tb := Fin.ext (by omega)
            rw [hfa, hfb, e]
            have h2 : s sa < d := hsd sa
            omega
          · obtain ⟨ta, hta, sa, hsa, hfa⟩ := gapRecon_of_inner (i := i) (j := j) a (by omega) ha2
            obtain ⟨tb, htb, hfb⟩ := gapRecon_of_gt (i := i) hij b (by omega)
            rw [hfa, hfb]
            have h1 : t ta ≤ t tb := ht.monotone (show ta.val ≤ tb.val by omega)
            have h2 : s sa < d := hsd sa
            have hsale : s sa ≤ d := le_of_lt h2
            omega
    · by_cases ha3 : a.val = j.val
      · by_cases hb1 : b.val ≤ i.val
        · exfalso; omega
        · by_cases hb2 : b.val < j.val
          · exfalso; omega
          · by_cases hb3 : b.val = j.val
            · exfalso; omega
            · obtain ⟨ta, hta, hfa⟩ := gapRecon_of_eq (i := i) hij a ha3
              obtain ⟨tb, htb, hfb⟩ := gapRecon_of_gt (i := i) hij b (by omega)
              rw [hfa, hfb]
              have h1 : t ta < t tb := ht (Fin.lt_def.mpr (show ta.val < tb.val by omega))
              omega
      · by_cases hb1 : b.val ≤ i.val
        · exfalso; omega
        · by_cases hb2 : b.val < j.val
          · exfalso; omega
          · by_cases hb3 : b.val = j.val
            · exfalso; omega
            · obtain ⟨ta, hta, hfa⟩ := gapRecon_of_gt (i := i) hij a (by omega)
              obtain ⟨tb, htb, hfb⟩ := gapRecon_of_gt (i := i) hij b (by omega)
              rw [hfa, hfb]
              have h1 : t ta < t tb := ht (Fin.lt_def.mpr (show ta.val < tb.val by omega))
              omega

theorem gapRecon_lt {i j : Fin k} (hij : i.val < j.val) {d n : ℕ} (hdn : d ≤ n)
    {s : Fin (j.val - i.val - 1) → ℕ} {t : Fin (k - (j.val - i.val)) → ℕ}
    (hsd : ∀ x, s x < d) (ht : ∀ x, t x < n - d) (c : Fin k) :
    gapRecon i j d s t c < n := by
  by_cases hc1 : c.val ≤ i.val
  · obtain ⟨tc, htc, hform⟩ := gapRecon_of_le (i := i) (j := j) c hc1
    rw [hform]
    have h1 := ht tc
    omega
  · by_cases hc2 : c.val < j.val
    · obtain ⟨tc, htc, sc, hsc, hform⟩ := gapRecon_of_inner (i := i) (j := j) c (by omega) hc2
      rw [hform]
      have h1 := ht tc
      have h2 := hsd sc
      omega
    · by_cases hc3 : c.val = j.val
      · obtain ⟨tc, htc, hform⟩ := gapRecon_of_eq hij c hc3
        rw [hform]
        have h1 := ht tc
        omega
      · obtain ⟨tc, htc, hform⟩ := gapRecon_of_gt hij c (by omega)
        rw [hform]
        have h1 := ht tc
        omega

theorem gapRecon_gapInner {i j : Fin k} (hij : i.val < j.val) {d : ℕ}
    {s : Fin (j.val - i.val - 1) → ℕ} {t : Fin (k - (j.val - i.val)) → ℕ}
    (x : Fin (j.val - i.val - 1)) : gapInner i j (gapRecon i j d s t) x = s x := by
  obtain ⟨tc, htc, sc, hsc, hform⟩ := gapRecon_of_inner (i := i) (j := j)
    (⟨i.val + 1 + x.val, by have h1 := x.isLt; have h2 := j.isLt; omega⟩ : Fin k)
    (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
  obtain ⟨ti, hti, hformi⟩ := gapRecon_of_le (i := i) (j := j) i le_rfl
  have hscv : sc.val = i.val + 1 + x.val - (i.val + 1) := hsc
  have htcv : tc.val = i.val := htc
  unfold gapInner
  rw [hform, hformi]
  have e2 : tc = ti := Fin.ext (by omega)
  have e3 : sc = x := Fin.ext (by omega)
  rw [e2, e3]
  omega

theorem gapRecon_gapOuter {i j : Fin k} (hij : i.val < j.val) {d : ℕ}
    {s : Fin (j.val - i.val - 1) → ℕ} {t : Fin (k - (j.val - i.val)) → ℕ}
    (x : Fin (k - (j.val - i.val))) : gapOuter i j d (gapRecon i j d s t) x = t x := by
  unfold gapOuter
  by_cases hx : x.val ≤ i.val
  · rw [if_pos hx]
    obtain ⟨tc, htc, hform⟩ := gapRecon_of_le (i := i) (j := j)
      (⟨x.val, by have h1 := x.isLt; omega⟩ : Fin k) hx
    have htcv : tc.val = x.val := htc
    rw [hform]
    have e : tc = x := Fin.ext (by omega)
    rw [e]
  · rw [if_neg hx]
    obtain ⟨tc, htc, hform⟩ := gapRecon_of_gt hij
      (⟨x.val + (j.val - i.val), by have h1 := x.isLt; have h2 := j.isLt; omega⟩ : Fin k)
      (by simp only [Fin.val_mk]; omega)
    have htcv : tc.val = x.val + (j.val - i.val) - (j.val - i.val) := htc
    rw [hform]
    have e : tc = x := Fin.ext (by omega)
    rw [e]
    omega

theorem gapInner_lt {i j : Fin k} (hij : i.val < j.val) {d : ℕ} {u : Fin k → ℕ}
    (hu : StrictMono u) (hgap : u j = u i + d) (x : Fin (j.val - i.val - 1)) :
    gapInner i j u x ∈ Finset.Ioo 0 d := by
  have hx := x.isLt
  have h1 : u i < u ⟨i.val + 1 + x.val, by have h1 := x.isLt; have h2 := j.isLt; omega⟩ :=
    hu (Fin.lt_def.mpr (show i.val < i.val + 1 + x.val by omega) :
      i < ⟨i.val + 1 + x.val, by have h1 := x.isLt; have h2 := j.isLt; omega⟩)
  have h2 : u ⟨i.val + 1 + x.val, by have h1 := x.isLt; have h2 := j.isLt; omega⟩ < u j :=
    hu (Fin.lt_def.mpr (show i.val + 1 + x.val < j.val by omega) :
      (⟨i.val + 1 + x.val, by have h1 := x.isLt; have h2 := j.isLt; omega⟩ : Fin k) < j)
  unfold gapInner
  simp only [Finset.mem_Ioo]
  omega

theorem gapOuter_lt {i j : Fin k} (hij : i.val < j.val) {d n : ℕ} {u : Fin k → ℕ}
    (hu : StrictMono u) (hgap : u j = u i + d) (hun : ∀ c, u c < n)
    (x : Fin (k - (j.val - i.val))) : gapOuter i j d u x ∈ Finset.range (n - d) := by
  unfold gapOuter
  by_cases hx : x.val ≤ i.val
  · rw [if_pos hx, Finset.mem_range]
    have h1 : u ⟨x.val, by have h1 := x.isLt; omega⟩ ≤ u i :=
      hu.monotone (show (⟨x.val, by have h1 := x.isLt; omega⟩ : Fin k).val ≤ i.val from hx)
    have h2 := hun j
    omega
  · rw [if_neg hx, Finset.mem_range]
    have h2 := hun ⟨x.val + (j.val - i.val), by have h1 := x.isLt; have h2 := j.isLt; omega⟩
    have h3 : u i < u ⟨x.val + (j.val - i.val), by have h1 := x.isLt; have h2 := j.isLt; omega⟩ :=
      hu (Fin.lt_def.mpr (show i.val < x.val + (j.val - i.val) by omega) :
        i < ⟨x.val + (j.val - i.val), by have h1 := x.isLt; have h2 := j.isLt; omega⟩)
    have hle2 : u ⟨x.val + (j.val - i.val), by have h1 := x.isLt; have h2 := j.isLt; omega⟩ - d ≤
        n - d := Nat.sub_le_sub_right (le_of_lt h2) d
    have htlestrict : u ⟨x.val + (j.val - i.val), by have h1 := x.isLt; have h2 := j.isLt; omega⟩ - d <
        n - d := by
      have hgap' : u j = u i + d := hgap
      have hnj := hun j
      have hlt2 : u (⟨x.val + (j.val - i.val), by have h1 := x.isLt; have h2 := j.isLt; omega⟩ : Fin k) < n := h2
      omega
    omega

theorem gapRecon_gapInner_self {i j : Fin k} (hij : i.val < j.val) {d : ℕ} (hd : 1 ≤ d)
    {u : Fin k → ℕ} (hu : StrictMono u) (hgap : u j = u i + d) (c : Fin k) :
    gapRecon i j d (gapInner i j u) (gapOuter i j d u) c = u c := by
  by_cases hc1 : c.val ≤ i.val
  · obtain ⟨tc, htc, hform⟩ := gapRecon_of_le (i := i) (j := j) c hc1
    rw [hform]
    have htc_le : tc.val ≤ i.val := by omega
    unfold gapOuter
    rw [if_pos htc_le]
    exact congrArg u (Fin.ext htc)
  · by_cases hc2 : c.val < j.val
    · obtain ⟨tc, htc, sc, hsc, hform⟩ := gapRecon_of_inner (i := i) (j := j) c (by omega) hc2
      rw [hform]
      have hscv : sc.val = c.val - (i.val + 1) := hsc
      have htcv : tc.val = i.val := htc
      have e1 : gapOuter i j d u tc = u i := by
        have htc_le : tc.val ≤ i.val := by omega
        unfold gapOuter
        rw [if_pos htc_le]
        exact congrArg u (Fin.ext htc)
      have e2 : gapInner i j u sc = u c - u i := by
        unfold gapInner
        have eidxv : i.val + 1 + sc.val = c.val := by omega
        have eidx : (⟨i.val + 1 + sc.val, by have h1 := sc.isLt; have h2 := j.isLt; omega⟩ :
            Fin k) = c := Fin.ext eidxv
        rw [eidx]
      rw [e1, e2]
      have h3 : u i < u c := hu (Fin.lt_def.mpr (show i.val < c.val by omega))
      omega
    · by_cases hc3 : c.val = j.val
      · obtain ⟨tc, htc, hform⟩ := gapRecon_of_eq hij c hc3
        rw [hform]
        have htcv : tc.val = i.val := htc
        have e1 : gapOuter i j d u tc = u i := by
          have htc_le : tc.val ≤ i.val := by omega
          unfold gapOuter
          rw [if_pos htc_le]
          exact congrArg u (Fin.ext htc)
        rw [e1]
        have e : c = j := Fin.ext hc3
        rw [e]
        exact hgap.symm
      · obtain ⟨tc, htc, hform⟩ := gapRecon_of_gt hij c (by omega)
        rw [hform]
        have htcv : tc.val = c.val - (j.val - i.val) := htc
        have htc_gt : ¬ tc.val ≤ i.val := by omega
        have e1 : gapOuter i j d u tc =
            u ⟨tc.val + (j.val - i.val), by have h1 := tc.isLt; have h2 := j.isLt; omega⟩ - d := by
          unfold gapOuter
          rw [if_neg htc_gt]
        rw [e1]
        have eidxv : tc.val + (j.val - i.val) = c.val := by omega
        have eidx : (⟨tc.val + (j.val - i.val),
            by have h1 := tc.isLt; have h2 := j.isLt; omega⟩ : Fin k) = c := Fin.ext eidxv
        rw [eidx]
        have h3 : u j ≤ u c := hu.monotone (show j.val ≤ c.val by omega)
        omega

/-- The gap count: strictly monotone tuples with `(v j).1 = (v i).1 + d`. -/
theorem gap_count (i j : Fin k) (hij : i.val < j.val) {d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    (Finset.univ.filter (fun v : Fin k → Fin n =>
      StrictMono v ∧ (v j).1 = (v i).1 + d)).card =
      (d - 1).choose (j.val - i.val - 1) * (n - d).choose (k - (j.val - i.val)) := by
  classical
  have hcard : (Finset.univ.filter (fun v : Fin k → Fin n =>
        StrictMono v ∧ (v j).1 = (v i).1 + d)).card =
      ((Finset.Ioo 0 d).powersetCard (j.val - i.val - 1) ×ˢ
        (Finset.range (n - d)).powersetCard (k - (j.val - i.val))).card := by
    refine Finset.card_bij'
      (fun v _ => (Finset.univ.image (gapInner i j (fun c => (v c).1)),
        Finset.univ.image (gapOuter i j d (fun c => (v c).1))))
      (fun p hp => fun c => ⟨gapRecon i j d
        (p.1.orderEmbOfFin (by
          have hpmem := Finset.mem_product.mp hp
          exact (Finset.mem_powersetCard.mp hpmem.1).2))
        (p.2.orderEmbOfFin (by
          have hpmem := Finset.mem_product.mp hp
          exact (Finset.mem_powersetCard.mp hpmem.2).2)) c, by
        have hpmem := Finset.mem_product.mp hp
        have hp1 : p.1 ⊆ Finset.Ioo 0 d := (Finset.mem_powersetCard.mp hpmem.1).1
        have hp2 : p.2 ⊆ Finset.range (n - d) := (Finset.mem_powersetCard.mp hpmem.2).1
        exact gapRecon_lt hij hd2
          (fun x => (Finset.mem_Ioo.mp (hp1 (Finset.orderEmbOfFin_mem p.1 _ x))).2)
          (fun x => Finset.mem_range.mp (hp2 (Finset.orderEmbOfFin_mem p.2 _ x))) c⟩)
      ?_ ?_ ?_ ?_
    · intro v hv
      have hvSM : StrictMono v := (Finset.mem_filter.mp hv).2.1
      have hgapv : (v j).1 = (v i).1 + d := (Finset.mem_filter.mp hv).2.2
      have hu : StrictMono (fun c => (v c).1) := fun a b hab => Fin.lt_def.mp (hvSM hab)
      have hgapu : (fun c => (v c).1) j = (fun c => (v c).1) i + d := hgapv
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
          exact gapInner_lt hij hu hgapu t
        · rw [Finset.card_image_of_injective _ (gapInner_strictMono hu).injective,
            Finset.card_univ, Fintype.card_fin]
      · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
          exact gapOuter_lt hij hu hgapu (fun c => (v c).isLt) t
        · rw [Finset.card_image_of_injective _ (gapOuter_strictMono hij hu hgapu).injective,
            Finset.card_univ, Fintype.card_fin]
    · intro p hp
      have hpmem := Finset.mem_product.mp hp
      have hp1 := Finset.mem_powersetCard.mp hpmem.1
      have hp2 := Finset.mem_powersetCard.mp hpmem.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro a b hab
        exact gapRecon_strictMono hij hd1
          (p.1.orderEmbOfFin hp1.2).strictMono (p.2.orderEmbOfFin hp2.2).strictMono
          (fun x => (Finset.mem_Ioo.mp (hp1.1 (Finset.orderEmbOfFin_mem p.1 hp1.2 x))).1)
          (fun x => (Finset.mem_Ioo.mp (hp1.1 (Finset.orderEmbOfFin_mem p.1 hp1.2 x))).2) hab
      · obtain ⟨tj, htj, hfj⟩ := gapRecon_of_eq hij (i := i) (j := j)
          (s := ⇑(p.1.orderEmbOfFin hp1.2)) (t := ⇑(p.2.orderEmbOfFin hp2.2)) j rfl
        obtain ⟨ti, hti, hfi⟩ := gapRecon_of_le (i := i) (j := j)
          (s := ⇑(p.1.orderEmbOfFin hp1.2)) (t := ⇑(p.2.orderEmbOfFin hp2.2)) i le_rfl
        have e : tj = ti := Fin.ext (by omega)
        show (⟨gapRecon i j d (⇑(p.1.orderEmbOfFin hp1.2))
            (⇑(p.2.orderEmbOfFin hp2.2)) j, by
          exact gapRecon_lt hij hd2
            (fun x => (Finset.mem_Ioo.mp (hp1.1 (Finset.orderEmbOfFin_mem p.1 hp1.2 x))).2)
            (fun x => Finset.mem_range.mp (hp2.1 (Finset.orderEmbOfFin_mem p.2 hp2.2 x))) j⟩ : Fin n).val =
          (⟨gapRecon i j d (⇑(p.1.orderEmbOfFin hp1.2))
            (⇑(p.2.orderEmbOfFin hp2.2)) i, by
          exact gapRecon_lt hij hd2
            (fun x => (Finset.mem_Ioo.mp (hp1.1 (Finset.orderEmbOfFin_mem p.1 hp1.2 x))).2)
            (fun x => Finset.mem_range.mp (hp2.1 (Finset.orderEmbOfFin_mem p.2 hp2.2 x))) i⟩ : Fin n).val + d
        simp only [Fin.val_mk]
        rw [hfj, hfi, e]
    · intro v hv
      have hvSM : StrictMono v := (Finset.mem_filter.mp hv).2.1
      have hgapv : (v j).1 = (v i).1 + d := (Finset.mem_filter.mp hv).2.2
      have hu : StrictMono (fun c => (v c).1) := fun a b hab => Fin.lt_def.mp (hvSM hab)
      have hgapu : (fun c => (v c).1) j = (fun c => (v c).1) i + d := hgapv
      funext c
      apply Fin.ext
      show gapRecon i j d
          ((Finset.univ.image (gapInner i j (fun c => (v c).1))).orderEmbOfFin (by
            rw [Finset.card_image_of_injective _ (gapInner_strictMono hu).injective,
              Finset.card_univ, Fintype.card_fin]))
          ((Finset.univ.image (gapOuter i j d (fun c => (v c).1))).orderEmbOfFin (by
            rw [Finset.card_image_of_injective _ (gapOuter_strictMono hij hu hgapu).injective,
              Finset.card_univ, Fintype.card_fin])) c = (v c).1
      have e1 : ∀ h : (Finset.univ.image (gapInner i j (fun c => (v c).1))).card =
            j.val - i.val - 1,
          (Finset.univ.image (gapInner i j (fun c => (v c).1))).orderEmbOfFin h =
            (gapInner i j (fun c => (v c).1)) :=
        fun h => (Finset.orderEmbOfFin_unique h
          (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
          (gapInner_strictMono hu)).symm
      have e2 : ∀ h : (Finset.univ.image (gapOuter i j d (fun c => (v c).1))).card =
            k - (j.val - i.val),
          (Finset.univ.image (gapOuter i j d (fun c => (v c).1))).orderEmbOfFin h =
            (gapOuter i j d (fun c => (v c).1)) :=
        fun h => (Finset.orderEmbOfFin_unique h
          (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
          (gapOuter_strictMono hij hu hgapu)).symm
      rw [e1, e2]
      exact gapRecon_gapInner_self hij hd1 hu hgapu c
    · intro p hp
      have hpmem := Finset.mem_product.mp hp
      have hp1 := Finset.mem_powersetCard.mp hpmem.1
      have hp2 := Finset.mem_powersetCard.mp hpmem.2
      apply Prod.ext
      · show Finset.univ.image (gapInner i j (gapRecon i j d
            (p.1.orderEmbOfFin hp1.2) (p.2.orderEmbOfFin hp2.2))) = p.1
        have hfun : gapInner i j (gapRecon i j d (p.1.orderEmbOfFin hp1.2)
            (p.2.orderEmbOfFin hp2.2)) = ⇑(p.1.orderEmbOfFin hp1.2) :=
          funext fun x => gapRecon_gapInner hij x
        rw [hfun]
        exact Finset.image_orderEmbOfFin_univ p.1 hp1.2
      · show Finset.univ.image (gapOuter i j d (gapRecon i j d
            (p.1.orderEmbOfFin hp1.2) (p.2.orderEmbOfFin hp2.2))) = p.2
        have hfun : gapOuter i j d (gapRecon i j d (p.1.orderEmbOfFin hp1.2)
            (p.2.orderEmbOfFin hp2.2)) = ⇑(p.2.orderEmbOfFin hp2.2) :=
          funext fun x => gapRecon_gapOuter hij x
        rw [hfun]
        exact Finset.image_orderEmbOfFin_univ p.2 hp2.2
  rw [hcard, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Nat.card_Ioo, Finset.card_range]
  simp

end ToricPromotionPath
