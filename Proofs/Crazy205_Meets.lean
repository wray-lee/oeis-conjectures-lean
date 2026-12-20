import Proofs.Crazy205_Reduce
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Range
import Mathlib.Data.List.Count
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
Meets（Crazy205_Reduce 的假设 2）：E 非空时每个 filled 格双向可达主对角格。
本模块直接证明该可达性。
-/

namespace Crazy205Spec

open List Finset

variable {n k : Nat} {E : List Nat}

def lay (n i j : Nat) : Nat := (i + n - j) % n

theorem filled_iff {i j : Nat} : Filled n k i j ↔ (i + n - j) % n < k := by
  simp [Filled, filledB]

theorem mem_range'_iff {x : Nat} : x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

theorem mem_filledInRow {i j : Nat} :
    j ∈ filledInRow n k i ↔ 1 ≤ j ∧ j ≤ n ∧ Filled n k i j := by
  simp only [filledInRow, List.mem_filter, mem_range'_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h1.2, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem mem_filledInCol {i j : Nat} :
    i ∈ filledInCol n k j ↔ 1 ≤ i ∧ i ≤ n ∧ Filled n k i j := by
  simp only [filledInCol, List.mem_filter, mem_range'_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h1.2, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem range'_pairwise : (List.range' 1 n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hij hi hj
  simp only [List.getElem_range']
  omega

theorem filledInRow_pairwise {i : Nat} : (filledInRow n k i).Pairwise (· < ·) :=
  range'_pairwise.filter _

theorem filledInCol_pairwise {j : Nat} : (filledInCol n k j).Pairwise (· < ·) :=
  range'_pairwise.filter _

/-- 在 ZMod n 中 ((i+n-j)%n) 的 cast 等于 i-j（n 的 cast 为 0）。 -/
theorem lay_cast {i j : Nat} (h : j ≤ i + n) :
    (((i + n - j) % n : Nat) : ZMod n) = (i : ZMod n) - (j : ZMod n) := by
  rw [ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add]
  simp

theorem mod_eq_of_cast_eq {x a : Nat} (hn : 0 < n) (ha : a < n)
    (h : ((x % n : Nat) : ZMod n) = (a : ZMod n)) : x % n = a := by
  have h2 : (x % n : ZMod n).val = (a : ZMod n).val := by rw [h]
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt ha] at h2
  exact h2

/-- (i+n-j)%n 在 [1,n] 上单射。 -/
theorem lay_inj_on {i j1 j2 : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (h1 : 1 ≤ j1) (h1' : j1 ≤ n) (h2 : 1 ≤ j2) (h2' : j2 ≤ n)
    (heq : (i + n - j1) % n = (i + n - j2) % n) : j1 = j2 := by
  have hn : 0 < n := by omega
  have key : (j1 : ZMod n) = (j2 : ZMod n) := by
    have h1z : (((i + n - j1) % n : Nat) : ZMod n)
        = (((i + n - j2) % n : Nat) : ZMod n) := by rw [heq]
    rw [lay_cast (by omega : j1 ≤ i + n), lay_cast (by omega : j2 ≤ i + n)] at h1z
    exact sub_right_injective h1z
  have hmod : j1 % n = j2 % n := (ZMod.natCast_eq_natCast_iff j1 j2 n).mp key
  rcases Nat.lt_or_ge j1 n with hj | hj
  · rw [Nat.mod_eq_of_lt hj] at hmod
    rcases Nat.lt_or_ge j2 n with hj2 | hj2
    · rw [Nat.mod_eq_of_lt hj2] at hmod; exact hmod
    · have hj2eq : j2 = n := by omega
      rw [hj2eq, Nat.mod_self] at hmod
      omega
  · have hjj1 : j1 = n := by omega
    rw [hjj1, Nat.mod_self] at hmod
    rcases Nat.lt_or_ge j2 n with hj2 | hj2
    · rw [Nat.mod_eq_of_lt hj2] at hmod; omega
    · have hj2eq : j2 = n := by omega
      rw [hjj1, hj2eq]

/-- filledInRow 长度 = k。 -/
theorem filledInRow_length (hk : 0 < k) (hkn : k ≤ n) {i : Nat}
    (hi : 1 ≤ i) (hi' : i ≤ n) : (filledInRow n k i).length = k := by
  classical
  have hn : 0 < n := by omega
  have hnodup : (filledInRow n k i).Nodup := (range'_pairwise.nodup).filter _
  have himg : ((filledInRow n k i).toFinset.image (fun j => (i + n - j) % n))
      = Finset.range k := by
    apply le_antisymm
    · intro a ha
      simp only [Finset.mem_image, List.mem_toFinset] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      rw [mem_filledInRow] at hj
      simp only [Finset.mem_range]
      exact filled_iff.mp hj.2.2
    · intro a ha
      simp only [Finset.mem_range] at ha
      set j0 := ((i + n - a - 1) % n) + 1 with hj0def
      have hj01 : 1 ≤ j0 := by omega
      have hj0n : j0 ≤ n := by
        have hlt : (i + n - a - 1) % n < n := Nat.mod_lt _ hn
        omega
      have hfj0 : (i + n - j0) % n = a := by
        apply mod_eq_of_cast_eq hn (by omega : a < n)
        rw [lay_cast (by omega : j0 ≤ i + n)]
        have hj0cast : (j0 : ZMod n) = ((i + n - a - 1 : Nat) : ZMod n) + 1 := by
          rw [hj0def, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
        have hcast : ((i + n - a - 1 : Nat) : ZMod n)
            = (i : ZMod n) - (a : ZMod n) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i + n - a), Nat.cast_sub (by omega : a ≤ i + n),
            Nat.cast_add]
          simp
        rw [hj0cast, hcast]
        ring
      simp only [Finset.mem_image, List.mem_toFinset]
      refine ⟨j0, ?_, hfj0⟩
      rw [mem_filledInRow]
      exact ⟨hj01, hj0n, filled_iff.mpr (by rw [hfj0]; exact ha)⟩
  have hcard : ((filledInRow n k i).toFinset.image (fun j => (i + n - j) % n)).card = k := by
    rw [himg]; simp
  have hinj : ∀ j ∈ (filledInRow n k i).toFinset, ∀ j' ∈ (filledInRow n k i).toFinset,
      (i + n - j) % n = (i + n - j') % n → j = j' := by
    intro j hj j' hj' heq
    simp only [List.mem_toFinset, mem_filledInRow] at hj hj'
    exact lay_inj_on hi hi' hj.1 hj.2.1 hj'.1 hj'.2.1 heq
  rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup] at hcard
  exact hcard

/-- filledInCol 长度 = k。 -/
theorem filledInCol_length (hk : 0 < k) (hkn : k ≤ n) {j : Nat}
    (hj : 1 ≤ j) (hj' : j ≤ n) : (filledInCol n k j).length = k := by
  classical
  have hn : 0 < n := by omega
  have hnodup : (filledInCol n k j).Nodup := (range'_pairwise.nodup).filter _
  have himg : ((filledInCol n k j).toFinset.image (fun i => (i + n - j) % n))
      = Finset.range k := by
    apply le_antisymm
    · intro a ha
      simp only [Finset.mem_image, List.mem_toFinset] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      rw [mem_filledInCol] at hi
      simp only [Finset.mem_range]
      exact filled_iff.mp hi.2.2
    · intro a ha
      simp only [Finset.mem_range] at ha
      set i0 := ((a + j - 1) % n) + 1 with hi0def
      have hi01 : 1 ≤ i0 := by omega
      have hi0n : i0 ≤ n := by
        have hlt : (a + j - 1) % n < n := Nat.mod_lt _ hn
        omega
      have hfi0 : (i0 + n - j) % n = a := by
        apply mod_eq_of_cast_eq hn (by omega : a < n)
        rw [lay_cast (by omega : j ≤ i0 + n)]
        have hi0cast : (i0 : ZMod n) = ((a + j - 1 : Nat) : ZMod n) + 1 := by
          rw [hi0def, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
        have hcast : ((a + j - 1 : Nat) : ZMod n) = (a : ZMod n) + (j : ZMod n) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ a + j), Nat.cast_add, Nat.cast_one]
        rw [hi0cast, hcast]
        ring
      simp only [Finset.mem_image, List.mem_toFinset]
      refine ⟨i0, ?_, hfi0⟩
      rw [mem_filledInCol]
      exact ⟨hi01, hi0n, filled_iff.mpr (by rw [hfi0]; exact ha)⟩
  have hcard : ((filledInCol n k j).toFinset.image (fun i => (i + n - j) % n)).card = k := by
    rw [himg]; simp
  have hinj : ∀ i ∈ (filledInCol n k j).toFinset, ∀ i' ∈ (filledInCol n k j).toFinset,
      (i + n - j) % n = (i' + n - j) % n → i = i' := by
    intro i hi i' hi' heq
    simp only [List.mem_toFinset, mem_filledInCol] at hi hi'
    -- (i+n-j)%n 相等 ⇒ i≡i' ⇒ 相等
    have key : (i : ZMod n) = (i' : ZMod n) := by
      have h1z : (((i + n - j) % n : Nat) : ZMod n)
          = (((i' + n - j) % n : Nat) : ZMod n) := by rw [heq]
      rw [lay_cast (by omega : j ≤ i + n), lay_cast (by omega : j ≤ i' + n)] at h1z
      exact sub_left_injective h1z
    have hmod : i % n = i' % n := (ZMod.natCast_eq_natCast_iff i i' n).mp key
    rcases Nat.lt_or_ge i n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod
      rcases Nat.lt_or_ge i' n with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod; exact hmod
      · have heq2 : i' = n := by omega
        rw [heq2, Nat.mod_self] at hmod; omega
    · have heq1 : i = n := by omega
      rw [heq1, Nat.mod_self] at hmod
      rcases Nat.lt_or_ge i' n with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
      · have heq2 : i' = n := by omega
        rw [heq1, heq2]
  rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup] at hcard
  exact hcard


/-- 循环后继：下标 +1 取模长。 -/
def cycSucc (l : List Nat) (j : Nat) : Nat := l.getD ((l.idxOf j + 1) % l.length) j

/-- 循环前驱：下标 -1 取模长（写作 +len-1）。 -/
def cycPred (l : List Nat) (j : Nat) : Nat :=
  l.getD ((l.idxOf j + l.length - 1) % l.length) j

theorem cycSucc_spec {l : List Nat} (hl : 0 < l.length) (hnd : l.Nodup)
    {j : Nat} (hj : j ∈ l) :
    cycSucc l j ∈ l ∧ l.idxOf (cycSucc l j) = (l.idxOf j + 1) % l.length := by
  have hmodlt : (l.idxOf j + 1) % l.length < l.length := Nat.mod_lt _ hl
  have hget : cycSucc l j = l[(l.idxOf j + 1) % l.length]'hmodlt := by
    unfold cycSucc
    exact List.getD_eq_getElem _ _ hmodlt
  refine ⟨hget ▸ List.getElem_mem _, ?_⟩
  rw [hget]
  exact hnd.idxOf_getElem (⟨(l.idxOf j + 1) % l.length, hmodlt⟩ : Fin l.length) hmodlt

theorem cycPred_spec {l : List Nat} (hl : 0 < l.length) (hnd : l.Nodup)
    {j : Nat} (hj : j ∈ l) :
    cycPred l j ∈ l ∧ l.idxOf (cycPred l j) = (l.idxOf j + l.length - 1) % l.length := by
  have hmodlt : (l.idxOf j + l.length - 1) % l.length < l.length := Nat.mod_lt _ hl
  have hget : cycPred l j = l[(l.idxOf j + l.length - 1) % l.length]'hmodlt := by
    unfold cycPred
    exact List.getD_eq_getElem _ _ hmodlt
  refine ⟨hget ▸ List.getElem_mem _, ?_⟩
  rw [hget, hnd.idxOf_getElem (⟨(l.idxOf j + l.length - 1) % l.length, hmodlt⟩ : Fin l.length) hmodlt]

/-- 循环后继与前驱互逆（元素在表中）。 -/
theorem cycPred_cycSucc {l : List Nat} (hl : 0 < l.length) (hnd : l.Nodup)
    {j : Nat} (hj : j ∈ l) : cycPred l (cycSucc l j) = j := by
  obtain ⟨hmem, hidx⟩ := cycSucc_spec hl hnd hj
  have hlt : l.idxOf j < l.length := List.idxOf_lt_length_iff.mpr hj
  have hmod : ((l.idxOf j + 1) % l.length + l.length - 1) % l.length = l.idxOf j := by
    rcases Nat.lt_or_ge (l.idxOf j + 1) l.length with hc | hc
    · rw [Nat.mod_eq_of_lt hc]
      have h3 : (l.idxOf j + 1 + l.length - 1) % l.length
          = (l.idxOf j + l.length) % l.length := by congr 1; omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · have e : l.idxOf j + 1 = l.length := by omega
      rw [e, Nat.mod_self]
      have e2 : l.idxOf j = l.length - 1 := by omega
      have h4 : 0 + l.length - 1 = l.length - 1 := by omega
      rw [h4, Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length), e2]
  have h1 : cycPred l (cycSucc l j)
      = l[(l.idxOf (cycSucc l j) + l.length - 1) % l.length]'(Nat.mod_lt _ hl) := by
    unfold cycPred
    exact List.getD_eq_getElem _ _ (Nat.mod_lt _ hl)
  rw [h1, hidx]
  have hEq : l[((l.idxOf j + 1) % l.length + l.length - 1) % l.length]'(Nat.mod_lt _ hl)
      = l[l.idxOf j]'hlt := by
    simp only [hmod]
  rw [hEq, List.getElem_idxOf hlt]

theorem cycSucc_cycPred {l : List Nat} (hl : 0 < l.length) (hnd : l.Nodup)
    {j : Nat} (hj : j ∈ l) : cycSucc l (cycPred l j) = j := by
  obtain ⟨hmem, hidx⟩ := cycPred_spec hl hnd hj
  have hlt : l.idxOf j < l.length := List.idxOf_lt_length_iff.mpr hj
  have hmod : ((l.idxOf j + l.length - 1) % l.length + 1) % l.length = l.idxOf j := by
    rcases Nat.eq_zero_or_pos (l.idxOf j) with hz | hz
    · rw [hz]
      have e1 : (0 + l.length - 1) % l.length = l.length - 1 := by
        have hlt2 : 0 + l.length - 1 < l.length := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        omega
      rw [e1]
      have h3 : l.length - 1 + 1 = l.length := by omega
      rw [h3, Nat.mod_self]
    · have h1' : (l.idxOf j + l.length - 1) % l.length = l.idxOf j - 1 := by
        have h3 : l.idxOf j + l.length - 1 = (l.idxOf j - 1) + l.length := by omega
        rw [h3, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1']
      have h3 : (l.idxOf j - 1 + 1) % l.length = l.idxOf j := by
        rw [show l.idxOf j - 1 + 1 = l.idxOf j by omega, Nat.mod_eq_of_lt hlt]
      exact h3
  have h1 : cycSucc l (cycPred l j)
      = l[(l.idxOf (cycPred l j) + 1) % l.length]'(Nat.mod_lt _ hl) := by
    unfold cycSucc
    exact List.getD_eq_getElem _ _ (Nat.mod_lt _ hl)
  rw [h1, hidx]
  have hEq : l[((l.idxOf j + l.length - 1) % l.length + 1) % l.length]'(Nat.mod_lt _ hl)
      = l[l.idxOf j]'hlt := by
    simp only [hmod]
  rw [hEq, List.getElem_idxOf hlt]

/-- 行步展开：-(1) 行用 cycPred，其余用 cycSucc。列步 C≡1 恒 cycSucc。 -/
theorem rowStep_eq (i j : Nat) :
    (if (rFromE E) i = -1 then cycPred (filledInRow n k i) j
     else cycSucc (filledInRow n k i) j)
    = rowStep n k (rFromE E) i j := by
  unfold rowStep cycPred cycSucc rFromE
  by_cases h : E.contains i = true
  · simp [h]
  · simp [h]

theorem colStep_eq (i j : Nat) :
    colStep n k (fun _ => 1) i j = cycSucc (filledInCol n k j) i := by
  unfold colStep cycSucc
  simp

/-- moveE 展开为先行后列的循环邻居复合。 -/
theorem moveE_eq (p : Nat × Nat) :
    moveE n k E p
    = (cycSucc (filledInCol n k (rowStep n k (rFromE E) p.1 p.2)) p.1,
       rowStep n k (rFromE E) p.1 p.2) := by
  change crazyStep n k (rFromE E) (fun _ => 1) p = _
  unfold crazyStep
  simp only [colStep_eq]

/-- 层分段公式：1≤i,j≤n 时 lay 按 j≤i 与否分两段（无模运算）。 -/
theorem lay_piecewise {i j : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hj : 1 ≤ j) (hj' : j ≤ n) :
    lay n i j = if j ≤ i then i - j else i + n - j := by
  unfold lay
  by_cases h : j ≤ i
  · rw [if_pos h]
    have e : i + n - j = (i - j) + n := by omega
    rw [e, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [if_neg h]
    exact Nat.mod_eq_of_lt (by omega)

/-- lay=0 当且仅当 i=j（界内）。 -/
theorem lay_eq_zero_iff {i j : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hj : 1 ≤ j) (hj' : j ≤ n) : lay n i j = 0 ↔ i = j := by
  rw [lay_piecewise hi hi' hj hj']
  by_cases h : j ≤ i
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

/-- 严格递增列表中 idxOf 保序。 -/
theorem idxOf_lt_of_lt {l : List Nat} (hpair : l.Pairwise (· < ·))
    {x y : Nat} (hx : x ∈ l) (hy : y ∈ l) (hxy : x < y) :
    l.idxOf x < l.idxOf y := by
  have hxlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  have hylt : l.idxOf y < l.length := List.idxOf_lt_length_iff.mpr hy
  by_contra hcon
  push_neg at hcon
  rcases Nat.lt_or_eq_of_le hcon with hlt | heq
  · have h := hpair.rel_get_of_lt (a := ⟨l.idxOf y, hylt⟩) (b := ⟨l.idxOf x, hxlt⟩) hlt
    change (l[l.idxOf y]'hylt < l[l.idxOf x]'hxlt) at h
    rw [List.getElem_idxOf hxlt, List.getElem_idxOf hylt] at h
    omega
  · have e1 : l[l.idxOf x]'hxlt = x := List.getElem_idxOf hxlt
    have e2 : l[l.idxOf y]'hylt = y := List.getElem_idxOf hylt
    have e3 : x = y := by
      rw [← e1, ← e2]
      have hidx : l.idxOf x = l.idxOf y := heq.symm
      simp only [hidx]
    omega

/-- 严格递增列表中 getElem 的 idxOf 即下标。 -/
theorem idxOf_getElem' {l : List Nat} (hpair : l.Pairwise (· < ·))
    {t : Nat} (ht : t < l.length) : l.idxOf (l[t]'ht) = t :=
  hpair.nodup.idxOf_getElem (⟨t, ht⟩ : Fin l.length) ht

/-- 后继最小性：t 的元素 < x∈l ⇒ l[t+1] ≤ x。 -/
theorem getElem_succ_min {l : List Nat} (hpair : l.Pairwise (· < ·))
    {t : Nat} (ht1 : t + 1 < l.length) {x : Nat} (hx : x ∈ l)
    (hgt : l[t]'(by omega) < x) : l[t + 1]'ht1 ≤ x := by
  by_contra hcon
  push_neg at hcon
  have h1 : l.idxOf (l[t]'(by omega)) < l.idxOf x :=
    idxOf_lt_of_lt hpair (List.getElem_mem _) hx hgt
  rw [idxOf_getElem' hpair] at h1
  have h2 : l.idxOf x < l.idxOf (l[t + 1]'ht1) :=
    idxOf_lt_of_lt hpair hx (List.getElem_mem _) hcon
  rw [idxOf_getElem' hpair] at h2
  omega

/-- 前驱最大性：x∈l < l[t] ⇒ x ≤ l[t-1]（t≥1）。 -/
theorem getElem_pred_max {l : List Nat} (hpair : l.Pairwise (· < ·))
    {t : Nat} (ht : 1 ≤ t) (htl : t < l.length) {x : Nat} (hx : x ∈ l)
    (hlt : x < l[t]'htl) : x ≤ l[t - 1]'(by omega) := by
  by_contra hcon
  push_neg at hcon
  have h1 : l.idxOf x < l.idxOf (l[t]'htl) :=
    idxOf_lt_of_lt hpair hx (List.getElem_mem _) hlt
  rw [idxOf_getElem' hpair] at h1
  have h2 : l.idxOf (l[t - 1]'(by omega)) < l.idxOf x :=
    idxOf_lt_of_lt hpair (List.getElem_mem _) hx hcon
  rw [idxOf_getElem' hpair] at h2
  omega

/-- 列 lay 单射（同列 lay 相等 ⇒ 行相等）。 -/
theorem lay_col_inj {j i1 i2 : Nat} (hj : 1 ≤ j) (hj' : j ≤ n)
    (h1 : 1 ≤ i1) (h1' : i1 ≤ n) (h2 : 1 ≤ i2) (h2' : i2 ≤ n)
    (heq : lay n i1 j = lay n i2 j) : i1 = i2 := by
  have hn : 0 < n := by omega
  have key : (i1 : ZMod n) = (i2 : ZMod n) := by
    have h1z : ((lay n i1 j : Nat) : ZMod n) = ((lay n i2 j : Nat) : ZMod n) := by
      rw [heq]
    simp only [lay] at h1z
    rw [lay_cast (show j ≤ i1 + n by omega), lay_cast (show j ≤ i2 + n by omega)] at h1z
    exact sub_left_injective h1z
  have hmod : i1 % n = i2 % n := (ZMod.natCast_eq_natCast_iff i1 i2 n).mp key
  rcases Nat.lt_or_ge i1 n with hlt1 | hge1
  · rw [Nat.mod_eq_of_lt hlt1] at hmod
    rcases Nat.lt_or_ge i2 n with hlt2 | hge2
    · rw [Nat.mod_eq_of_lt hlt2] at hmod; exact hmod
    · have e2 : i2 = n := by omega
      rw [e2, Nat.mod_self] at hmod; omega
  · have e1 : i1 = n := by omega
    rw [e1, Nat.mod_self] at hmod
    rcases Nat.lt_or_ge i2 n with hlt2 | hge2
    · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
    · have e2 : i2 = n := by omega
      rw [e1, e2]

/-- 给定 lay 值 a<n 的列原像行及其 lay。 -/
theorem col_row_of_lay {j a : Nat} (hj : 1 ≤ j) (hj' : j ≤ n)
    (hn : 0 < n) (ha : a < n) :
    lay n (((a + j - 1) % n) + 1) j = a := by
  apply mod_eq_of_cast_eq hn ha
  rw [lay_cast (by
    have h1 : ((a + j - 1) % n) + 1 ≤ n := by
      have := Nat.mod_lt (a + j - 1) hn; omega
    omega : j ≤ (((a + j - 1) % n) + 1) + n)]
  have hc1 : (((a + j - 1) % n + 1 : Nat) : ZMod n)
      = ((a + j - 1 : Nat) : ZMod n) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
  have hc2 : ((a + j - 1 : Nat) : ZMod n) = (a : ZMod n) + (j : ZMod n) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a + j), Nat.cast_add, Nat.cast_one]
  rw [hc1, hc2]
  ring

/-- 列内 idxOf 的 lay 公式：idxOf = (lay - lay(head) + k) % k 的仿射版
    —— 更直接地，lay(col[t]) = (lay(col[0]) + t) % k。 -/
theorem lay_col_getElem_succ {j : Nat} (hj : 1 ≤ j) (hj' : j ≤ n)
    (hk : 0 < k) (hkn : k ≤ n) {t : Nat} (ht : t + 1 < k) :
    lay n ((filledInCol n k j)[t + 1]'(by
      rw [filledInCol_length hk hkn hj hj']; exact ht)) j
      = (lay n ((filledInCol n k j)[t]'(by
          rw [filledInCol_length hk hkn hj hj']; omega)) j + 1) % k := by
  classical
  have hn : 0 < n := by omega
  have hlen : (filledInCol n k j).length = k := filledInCol_length hk hkn hj hj'
  set i := (filledInCol n k j)[t]'(by rw [hlen]; omega) with hidef
  set i' := (filledInCol n k j)[t + 1]'(by rw [hlen]; exact ht) with hi'def
  obtain ⟨hi1, hi2, hf⟩ := mem_filledInCol.mp (List.getElem_mem (l := filledInCol n k j) (n := t) (by rw [hlen]; omega))
  obtain ⟨hi1', hi2', hf'⟩ := mem_filledInCol.mp (List.getElem_mem (l := filledInCol n k j) (n := t + 1) (by rw [hlen]; exact ht))
  have hlt1 : lay n i j < k := filled_iff.mp hf
  have hlt2 : lay n i' j < k := filled_iff.mp hf'
  have hgt : i < i' := by
    rw [hidef, hi'def]
    exact filledInCol_pairwise.rel_get_of_lt (by simp)
  -- 候选：a=(lay i +1)%k 的原像 i0 在表中且 i<i0<i' 将矛盾于最小性，除非 i'=i0。
  set a := (lay n i j + 1) % k with hadef
  have ha : a < k := Nat.mod_lt _ hk
  set i0 := ((a + j - 1) % n) + 1 with hi0def
  have hi01 : 1 ≤ i0 := by omega
  have hi0n : i0 ≤ n := by
    have := Nat.mod_lt (a + j - 1) hn; omega
  have hlay0 : lay n i0 j = a := col_row_of_lay hj hj' hn (by omega : a < n)
  have hi0mem : i0 ∈ filledInCol n k j := by
    rw [mem_filledInCol]
    exact ⟨hi01, hi0n, filled_iff.mpr (by show lay n i0 j < k; rw [hlay0]; exact ha)⟩
  -- 若 lay i < k-1：a = lay i +1 > lay i ⇒ i0 > i（同段比较由 lay_piecewise 分情形），
  -- 且 i0 与 i' 同 lay ⇒ i0=i'。若 lay i = k-1：a=0，i0=j；i' 为回绕后元素，同样由 lay 相等得 i'=i0。
  suffices h : i' = i0 by
    rw [h, hlay0, hadef]
  -- i0 与 i' 的 lay：lay i' 在 (lay i, lay i] 之间由最小性排除……需要 lay i' 的数值界：
  -- i' 是 i 的列后继且 i'>i，故 lay i' 与 lay i 同在「i'>i 的段」或回绕段。
  -- 分段比较：lay_piecewise 给出 lay(i), lay(i') 由 i、i' 与 j 的相对位置决定。
  by_cases hcase : lay n i j = k - 1
  · -- a=0，i0=j。lay i' 应为 0：i' 是回绕元素（i 是最后段的末端）。i'=j 由 lay 单射需证 lay i'=0。
    have ha0 : a = 0 := by
      rw [hadef, hcase, show k - 1 + 1 = k by omega, Nat.mod_self]
    have hi0j : i0 = j := by
      have h1 : lay n i0 j = 0 := by rw [hlay0, ha0]
      rw [lay_piecewise hi01 hi0n hj hj'] at h1
      by_cases hc : j ≤ i0
      · rw [if_pos hc] at h1; omega
      · rw [if_neg hc] at h1; omega
    -- lay i' = 0 的论证（不用 hmin）：
    have hlt'f : lay n i' j < k := filled_iff.mp hf'
    -- i' ≤ j 且 i' 在列中、i'>i、lay i = k-1 ⇒ i 在 j 之前回绕段或 i≥j。
    -- 逐子情形用 lay_piecewise 数值化：
    have hlay' : lay n i' j = 0 := by
      by_cases hc1 : j ≤ i
      · -- i≥j 且 lay i = k-1 ⇒ i=j+k-1；i'>i 给出 lay i' ≥ k 与 hlt'f 矛盾
        have hgtl : i < i' := hgt
        have e1 : lay n i j = i - j := by
          rw [lay_piecewise hi1 hi2 hj hj', if_pos hc1]
        have e2 : lay n i' j = i' - j := by
          rw [lay_piecewise hi1' hi2' hj hj', if_pos (by omega : j ≤ i')]
        have hieq : i - j = k - 1 := by
          have hc := hcase
          rw [e1] at hc
          exact hc
        have hge : k ≤ lay n i' j := by
          rw [e2]
          omega
        have hlt'' : lay n i' j < k := hlt'f
        exact absurd hge (by omega)
      · rw [lay_piecewise hi1 hi2 hj hj', if_neg hc1] at hcase
        -- i<j, lay i = n-(j-i) = k-1 ⇒ j-i = n-k+1。i' ≤ j 且 i'>i。
        -- lay i'：若 i'≤j 则 lay i' = n-(j-i') < n-(j-i) = k-1 且 > lay i 在回绕意义……
        -- 唯一可能使 lay i' = (lay i +1)%k = 0 的是 i'=j。
        have hl' : lay n i' j ≤ k - 1 := by
          have h1 : lay n i' j < k := hlt'f
          omega
        by_cases hc2 : j ≤ i'
        · have hmin2 : i' ≤ j := by
            have h := getElem_succ_min filledInCol_pairwise
              (by rw [hlen]; exact ht) (by
                rw [mem_filledInCol]
                exact ⟨hj, hj', filled_iff.mpr (by
                  show lay n j j < k
                  have h0 : lay n j j = 0 := by
                    rw [lay_piecewise hj hj' hj hj']; simp
                  rw [h0]; exact hk)⟩) (by
                rw [← hidef]; omega)
            exact h
          have heq : i' = j := by omega
          rw [lay_piecewise hi1' hi2' hj hj', if_pos hc2]
          have heq2 : (filledInCol n k j)[t + 1] = j := by rw [← hi'def]; exact heq
          rw [heq2]
          simp
        · rw [lay_piecewise hi1' hi2' hj hj', if_neg hc2] at *
          omega
    -- 由 lay i' = 0 与 i0=j 得 i'=i0（lay_col_inj）
    rw [hi0j]
    apply lay_col_inj hj hj' hi1' hi2' hj hj'
    have h0 : lay n j j = 0 := by
      rw [lay_piecewise hj hj' hj hj']
      simp
    rw [hlay', h0]
  · -- lay i < k-1：a = lay i + 1 ≤ k-1，同段且 i0>i；最小性 i'≤i0 且 i' 与 i 同段比较给出 lay i'≤a；
    -- 又 i'>i ⇒ lay i'≥lay i+1 = a（同段严格增）或回绕到 0 段……分段展开：
    have hlt : lay n i j < k - 1 := by omega
    have haeq : a = lay n i j + 1 := by
      rw [hadef, Nat.mod_eq_of_lt (by omega : lay n i j + 1 < k)]
    -- i0 > i：同 lay 比较（lay 分段单调）：若 i0≤i 则两子段情形均得 lay i0 ≤ lay i < a，矛盾。
    have hi0gt : i < i0 := by
      by_contra hcon
      push Not at hcon
      have e1 : lay n i j = if j ≤ i then i - j else i + n - j :=
        lay_piecewise hi1 hi2 hj hj'
      have e2 : lay n i0 j = if j ≤ i0 then i0 - j else i0 + n - j :=
        lay_piecewise hi01 hi0n hj hj'
      by_cases hc1 : j ≤ i <;> by_cases hc2 : j ≤ i0 <;>
        simp only [hc1, hc2, ↓reduceIte] at e1 e2 <;> omega
    -- lay i' = a：i'≤i0（最小性，因 i<i0）⇒ lay i'≤a（同段或回绕讨论）；i<i'⇒lay i'≥a。
    have hmin : i' ≤ i0 := getElem_succ_min filledInCol_pairwise
      (by rw [hlen]; exact ht) hi0mem (by
        rw [← hidef]; exact hi0gt)
    apply lay_col_inj hj hj' hi1' hi2' hi01 hi0n
    rw [hlay0, haeq]
    have e1 : lay n i j = if j ≤ i then i - j else i + n - j :=
      lay_piecewise hi1 hi2 hj hj'
    have e2 : lay n i' j = if j ≤ i' then i' - j else i' + n - j :=
      lay_piecewise hi1' hi2' hj hj'
    have hlt' : lay n i' j < k := filled_iff.mp hf'
    have e3 : lay n i0 j = if j ≤ i0 then i0 - j else i0 + n - j :=
      lay_piecewise hi01 hi0n hj hj'
    have h1 : lay n i0 j = lay n i j + 1 := by rw [hlay0, haeq]
    have hgt' : i < i' := hgt
    have hltn : lay n i j < k := filled_iff.mp hf
    rw [e1] at h1
    rw [e2, e1]
    split_ifs at e1 e2 e3 h1 ⊢ <;> omega

/-- 列 lay 差分链：lay(col[t]) = (lay(col[0]) + t) % k。 -/
theorem lay_col_chain {j : Nat} (hj : 1 ≤ j) (hj' : j ≤ n)
    (hk : 0 < k) (hkn : k ≤ n) {t : Nat} (ht : t < k) :
    lay n ((filledInCol n k j)[t]'(by
      rw [filledInCol_length hk hkn hj hj']; exact ht)) j
      = (lay n ((filledInCol n k j)[0]'(by
          rw [filledInCol_length hk hkn hj hj']; exact hk)) j + t) % k := by
  induction t with
  | zero =>
    simp only [Nat.add_zero]
    exact (Nat.mod_eq_of_lt (by
      have hmem : (filledInCol n k j)[0]'(by
          rw [filledInCol_length hk hkn hj hj']; exact hk) ∈ filledInCol n k j :=
        List.getElem_mem _
      obtain ⟨_, _, hf⟩ := mem_filledInCol.mp hmem
      exact filled_iff.mp hf)).symm
  | succ t ih =>
    have ht1 : t + 1 < k := ht
    have hstep := lay_col_getElem_succ hj hj' hk hkn ht1
    rw [hstep]
    have h2 := ih (by omega : t < k)
    rw [h2]
    rw [Nat.mod_add_mod]
    congr 1

/-- 列后继层律（完整版，含环绕）。 -/
theorem colSucc_lay {j i : Nat} (hj : 1 ≤ j) (hj' : j ≤ n)
    (hk : 0 < k) (hkn : k ≤ n) (hf : Filled n k i j)
    (hi : 1 ≤ i) (hi' : i ≤ n) :
    lay n (cycSucc (filledInCol n k j) i) j = (lay n i j + 1) % k := by
  classical
  have hn : 0 < n := by omega
  have hlen : (filledInCol n k j).length = k := filledInCol_length hk hkn hj hj'
  have hpair : (filledInCol n k j).Pairwise (· < ·) := filledInCol_pairwise
  have hnd : (filledInCol n k j).Nodup := hpair.nodup
  have hmem : i ∈ filledInCol n k j := mem_filledInCol.mpr ⟨hi, hi', hf⟩
  set t := (filledInCol n k j).idxOf i with htdef
  have htlt : t < k := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hmem
  obtain ⟨hmem', hidx'⟩ := cycSucc_spec (by rw [hlen]; exact hk) hnd hmem
  have hget : cycSucc (filledInCol n k j) i
      = (filledInCol n k j)[(t + 1) % k]'(by rw [hlen]; exact Nat.mod_lt _ hk) := by
    unfold cycSucc
    have hidx : ((filledInCol n k j).idxOf i + 1) % (filledInCol n k j).length
        = (t + 1) % k := by rw [← htdef, hlen]
    rw [hidx]
    exact List.getD_eq_getElem _ _ (by rw [hlen]; exact Nat.mod_lt _ hk)
  have hl0lt : lay n ((filledInCol n k j)[0]'(by rw [hlen]; exact hk)) j < k := by
    have hmem0 : (filledInCol n k j)[0]'(by rw [hlen]; exact hk) ∈ filledInCol n k j :=
      List.getElem_mem _
    obtain ⟨_, _, hf0⟩ := mem_filledInCol.mp hmem0
    exact filled_iff.mp hf0
  have hlayi : lay n i j
      = (lay n ((filledInCol n k j)[0]'(by rw [hlen]; exact hk)) j + t) % k := by
    have h1 := lay_col_chain hj hj' hk hkn (t := t) htlt
    have h2 : i = (filledInCol n k j)[t]'(by rw [hlen]; exact htlt) := by
      have h3 : (filledInCol n k j)[(filledInCol n k j).idxOf i]'(
          List.idxOf_lt_length_iff.mpr hmem) = i :=
        List.getElem_idxOf _
      have h4 : (filledInCol n k j)[t]'(by rw [hlen]; exact htlt)
          = (filledInCol n k j)[(filledInCol n k j).idxOf i]'(
              List.idxOf_lt_length_iff.mpr hmem) := by
        congr 1
      rw [h4, h3]
    rw [h2]
    exact h1
  have hlays : lay n (cycSucc (filledInCol n k j) i) j
      = (lay n ((filledInCol n k j)[0]'(by rw [hlen]; exact hk)) j + (t + 1) % k) % k := by
    rw [hget]
    exact lay_col_chain hj hj' hk hkn (Nat.mod_lt _ hk)
  rw [hlays, hlayi]
  set L := lay n ((filledInCol n k j)[0]'(by rw [hlen]; exact hk)) j with hL
  have hLk : L < k := hl0lt
  have e : (L + (t + 1) % k) % k = ((L + t) % k + 1) % k := by
    have key : (L + (t + 1) % k) ≡ ((L + t) % k + 1) [MOD k] := by
      have step1 : (L + (t + 1) % k) ≡ (L + (t + 1)) [MOD k] := by
        exact Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      have step2 : (L + (t + 1)) = (L + t) + 1 := by ring
      have step3 : ((L + t) + 1) ≡ ((L + t) % k + 1) [MOD k] := by
        exact ((Nat.mod_modEq _ _).add_right 1).symm
      exact step1.trans (step2.symm ▸ step3)
    have hlt1 : (L + (t + 1) % k) % k < k := Nat.mod_lt _ hk
    have hlt2 : ((L + t) % k + 1) % k < k := Nat.mod_lt _ hk
    have key2 : ((L + (t + 1) % k) % k) ≡ (((L + t) % k + 1) % k) [MOD k] :=
      (Nat.mod_modEq _ _).trans (key.trans (Nat.mod_modEq _ _).symm)
    exact Nat.ModEq.eq_of_lt_of_lt key2 hlt1 hlt2
  exact e


/-- 行内 lay 单射。 -/
theorem lay_row_inj {i j1 j2 : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (h1 : 1 ≤ j1) (h1' : j1 ≤ n) (h2 : 1 ≤ j2) (h2' : j2 ≤ n)
    (heq : lay n i j1 = lay n i j2) : j1 = j2 :=
  lay_inj_on hi hi' h1 h1' h2 h2' heq

/-- 给定 lay 值 a<n 的行内原像列：j0=(i+n-a-1)%n+1。 -/
theorem row_col_of_lay {i a : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hn : 0 < n) (ha : a < n) :
    lay n i (((i + n - a - 1) % n) + 1) = a := by
  apply mod_eq_of_cast_eq hn ha
  rw [lay_cast (by
    have h1 : ((i + n - a - 1) % n) + 1 ≤ n := by
      have := Nat.mod_lt (i + n - a - 1) hn; omega
    omega : (((i + n - a - 1) % n) + 1) ≤ i + n)]
  have hc1 : (((i + n - a - 1) % n + 1 : Nat) : ZMod n)
      = ((i + n - a - 1 : Nat) : ZMod n) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_mod]
  have hc2 : ((i + n - a - 1 : Nat) : ZMod n) = (i : ZMod n) - (a : ZMod n) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i + n - a), Nat.cast_sub (by omega : a ≤ i + n),
      Nat.cast_add]
    simp
  rw [hc1, hc2]
  ring

set_option maxHeartbeats 400000 in
/-- 行后继 lay 递减（t→t+1 非环绕）：候选原像 + 最小性 + lay 单射，同列版结构，
    数值化 have 后 omega（避免 lay 原子干扰）。 -/
theorem lay_row_getElem_succ {i : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hk : 0 < k) (hkn : k ≤ n) {t : Nat} (ht : t + 1 < k) :
    lay n i ((filledInRow n k i)[t + 1]'(by
      rw [filledInRow_length hk hkn hi hi']; exact ht)) =
      (lay n i ((filledInRow n k i)[t]'(by
          rw [filledInRow_length hk hkn hi hi']; omega)) + k - 1) % k := by
  classical
  have hn : 0 < n := by omega
  have hlen : (filledInRow n k i).length = k := filledInRow_length hk hkn hi hi'
  set j := (filledInRow n k i)[t]'(by rw [hlen]; omega) with hjdef
  set j' := (filledInRow n k i)[t + 1]'(by rw [hlen]; exact ht) with hj'def
  obtain ⟨h1, h2, hf⟩ := mem_filledInRow.mp (List.getElem_mem (l := filledInRow n k i) (n := t) (by rw [hlen]; omega))
  obtain ⟨h1', h2', hf'⟩ := mem_filledInRow.mp (List.getElem_mem (l := filledInRow n k i) (n := t + 1) (by rw [hlen]; exact ht))
  have hlt1 : lay n i j < k := filled_iff.mp hf
  have hlt2 : lay n i j' < k := filled_iff.mp hf'
  have hgt : j < j' := filledInRow_pairwise.rel_get_of_lt (by simp)
  set a := (lay n i j + k - 1) % k with hadef
  have ha : a < k := Nat.mod_lt _ hk
  set j0 := (((i + n - a - 1) % n) + 1) with hj0def
  have hj01 : 1 ≤ j0 := by omega
  have hj0n : j0 ≤ n := by
    have := Nat.mod_lt (i + n - a - 1) hn; omega
  have hlay0 : lay n i j0 = a := row_col_of_lay hi hi' hn (by omega : a < n)
  have hj0mem : j0 ∈ filledInRow n k i := by
    rw [mem_filledInRow]
    exact ⟨hj01, hj0n, filled_iff.mpr (by show lay n i j0 < k; rw [hlay0]; exact ha)⟩
  have hdisj : (1 ≤ lay n i j ∧ a = lay n i j - 1) ∨ (lay n i j = 0 ∧ a = k - 1) := by
    rw [hadef]
    by_cases hz : lay n i j = 0
    · right
      refine ⟨hz, ?_⟩
      rw [hz]
      have h9 : (0 + k - 1) % k = k - 1 := by
        have h10 : (0 + k - 1) = k - 1 := by omega
        rw [h10]
        exact Nat.mod_eq_of_lt (by omega)
      exact h9
    · left
      have h9 : lay n i j + k - 1 = (lay n i j - 1) + k := by omega
      rw [h9, Nat.add_mod_right]
      exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
  have hj0num : j0 = i + n - a ∨ (j0 = i - a ∧ a ≤ i) := by
    by_cases hw : i + n - a - 1 < n
    · left
      have h1 : (i + n - a - 1) % n = i + n - a - 1 := Nat.mod_eq_of_lt hw
      have h2 : j0 = (i + n - a - 1) + 1 := by rw [hj0def, h1]
      rw [h2]
      have h3 : a ≤ i + n - 1 := by omega
      omega
    · right
      have h1 : (i + n - a - 1) % n = i - a - 1 := by
        have h10 : i + n - a - 1 = (i - a - 1) + n := by omega
        rw [h10, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : j0 = (i - a - 1) + 1 := by rw [hj0def, h1]
      have h3 : a < i := by omega
      refine ⟨?_, by omega⟩
      rw [h2]
      omega
  have hj0gt : j < j0 := by
    by_contra hcon
    push Not at hcon
    by_cases hc1 : j ≤ i
    · have rj : lay n i j = i - j := by rw [lay_piecewise hi hi' h1 h2, if_pos hc1]
      have hlt1n : i - j < k := by rw [← rj]; exact hlt1
      by_cases hc2 : j0 ≤ i
      · have rj0 : lay n i j0 = i - j0 := by rw [lay_piecewise hi hi' hj01 hj0n, if_pos hc2]
        have r10 : i - j0 = a := by rw [← rj0]; exact hlay0
        by_cases hc3 : j' ≤ i
        · have rj' : lay n i j' = i - j' := by rw [lay_piecewise hi hi' h1' h2', if_pos hc3]
          have hlt2n : i - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
        · have rj' : lay n i j' = i + n - j' := by rw [lay_piecewise hi hi' h1' h2', if_neg hc3]
          have hlt2n : i + n - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
      · have rj0 : lay n i j0 = i + n - j0 := by rw [lay_piecewise hi hi' hj01 hj0n, if_neg hc2]
        have r10 : i + n - j0 = a := by rw [← rj0]; exact hlay0
        by_cases hc3 : j' ≤ i
        · have rj' : lay n i j' = i - j' := by rw [lay_piecewise hi hi' h1' h2', if_pos hc3]
          have hlt2n : i - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
        · have rj' : lay n i j' = i + n - j' := by rw [lay_piecewise hi hi' h1' h2', if_neg hc3]
          have hlt2n : i + n - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
    · have rj : lay n i j = i + n - j := by rw [lay_piecewise hi hi' h1 h2, if_neg hc1]
      have hlt1n : i + n - j < k := by rw [← rj]; exact hlt1
      by_cases hc2 : j0 ≤ i
      · have rj0 : lay n i j0 = i - j0 := by rw [lay_piecewise hi hi' hj01 hj0n, if_pos hc2]
        have r10 : i - j0 = a := by rw [← rj0]; exact hlay0
        by_cases hc3 : j' ≤ i
        · have rj' : lay n i j' = i - j' := by rw [lay_piecewise hi hi' h1' h2', if_pos hc3]
          have hlt2n : i - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
        · have rj' : lay n i j' = i + n - j' := by rw [lay_piecewise hi hi' h1' h2', if_neg hc3]
          have hlt2n : i + n - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
      · have rj0 : lay n i j0 = i + n - j0 := by rw [lay_piecewise hi hi' hj01 hj0n, if_neg hc2]
        have r10 : i + n - j0 = a := by rw [← rj0]; exact hlay0
        by_cases hc3 : j' ≤ i
        · have rj' : lay n i j' = i - j' := by rw [lay_piecewise hi hi' h1' h2', if_pos hc3]
          have hlt2n : i - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
        · have rj' : lay n i j' = i + n - j' := by rw [lay_piecewise hi hi' h1' h2', if_neg hc3]
          have hlt2n : i + n - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
  have hmin2 : j' ≤ j0 := getElem_succ_min filledInRow_pairwise
    (by rw [hlen]; exact ht) hj0mem (by rw [← hjdef]; exact hj0gt)
  have hlay' : lay n i j' = a := by
    by_cases hc1 : j ≤ i
    · have rj : lay n i j = i - j := by rw [lay_piecewise hi hi' h1 h2, if_pos hc1]
      have hlt1n : i - j < k := by rw [← rj]; exact hlt1
      by_cases hc2 : j0 ≤ i
      · have rj0 : lay n i j0 = i - j0 := by rw [lay_piecewise hi hi' hj01 hj0n, if_pos hc2]
        have r10 : i - j0 = a := by rw [← rj0]; exact hlay0
        by_cases hc3 : j' ≤ i
        · have rj' : lay n i j' = i - j' := by rw [lay_piecewise hi hi' h1' h2', if_pos hc3]
          have hlt2n : i - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> rw [rj'] at ⊢ <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
        · have rj' : lay n i j' = i + n - j' := by rw [lay_piecewise hi hi' h1' h2', if_neg hc3]
          have hlt2n : i + n - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> rw [rj'] at ⊢ <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
      · have rj0 : lay n i j0 = i + n - j0 := by rw [lay_piecewise hi hi' hj01 hj0n, if_neg hc2]
        have r10 : i + n - j0 = a := by rw [← rj0]; exact hlay0
        by_cases hc3 : j' ≤ i
        · have rj' : lay n i j' = i - j' := by rw [lay_piecewise hi hi' h1' h2', if_pos hc3]
          have hlt2n : i - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> rw [rj'] at ⊢ <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
        · have rj' : lay n i j' = i + n - j' := by rw [lay_piecewise hi hi' h1' h2', if_neg hc3]
          have hlt2n : i + n - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> rw [rj'] at ⊢ <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
    · have rj : lay n i j = i + n - j := by rw [lay_piecewise hi hi' h1 h2, if_neg hc1]
      have hlt1n : i + n - j < k := by rw [← rj]; exact hlt1
      by_cases hc2 : j0 ≤ i
      · have rj0 : lay n i j0 = i - j0 := by rw [lay_piecewise hi hi' hj01 hj0n, if_pos hc2]
        have r10 : i - j0 = a := by rw [← rj0]; exact hlay0
        by_cases hc3 : j' ≤ i
        · have rj' : lay n i j' = i - j' := by rw [lay_piecewise hi hi' h1' h2', if_pos hc3]
          have hlt2n : i - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> rw [rj'] at ⊢ <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
        · have rj' : lay n i j' = i + n - j' := by rw [lay_piecewise hi hi' h1' h2', if_neg hc3]
          have hlt2n : i + n - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> rw [rj'] at ⊢ <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
      · have rj0 : lay n i j0 = i + n - j0 := by rw [lay_piecewise hi hi' hj01 hj0n, if_neg hc2]
        have r10 : i + n - j0 = a := by rw [← rj0]; exact hlay0
        by_cases hc3 : j' ≤ i
        · have rj' : lay n i j' = i - j' := by rw [lay_piecewise hi hi' h1' h2', if_pos hc3]
          have hlt2n : i - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> rw [rj'] at ⊢ <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
        · have rj' : lay n i j' = i + n - j' := by rw [lay_piecewise hi hi' h1' h2', if_neg hc3]
          have hlt2n : i + n - j' < k := by rw [← rj']; exact hlt2
          rcases hdisj with hd | hd <;> rcases hj0num with hj0n | ⟨hj0n, hj0le⟩ <;>
            rw [rj] at hd <;> rw [rj'] at ⊢ <;> clear rj rj0 rj' hlt1 hlt2 hlay0 hf hf' hj0def hjdef hj'def <;> first | (have hd2 := hd; have hj0n2 := hj0n; have hj0le2 := hj0le; omega) | omega
  have hEq : j' = j0 :=
    lay_row_inj hi hi' h1' h2' hj01 hj0n (hlay'.trans hlay0.symm)
  rw [hEq, hlay0, hadef]

/-- 行 lay 差分链（后继方向）：lay(row[t]) = (lay(row[0]) + k - t) % k 经归纳改写为
    lay(row[t]) = (lay(row[0]) - t) mod k 的加法形式：(lay0 + (k - t) % k) % k。 -/
theorem lay_row_chain {i : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hk : 0 < k) (hkn : k ≤ n) {t : Nat} (ht : t < k) :
    lay n i ((filledInRow n k i)[t]'(by
      rw [filledInRow_length hk hkn hi hi']; exact ht))
      = (lay n i ((filledInRow n k i)[0]'(by
          rw [filledInRow_length hk hkn hi hi']; exact hk)) + (k - t) % k) % k := by
  induction t with
  | zero =>
    simp only [Nat.sub_zero]
    have hmem : (filledInRow n k i)[0]'(by
        rw [filledInRow_length hk hkn hi hi']; exact hk) ∈ filledInRow n k i :=
      List.getElem_mem _
    obtain ⟨_, _, hf⟩ := mem_filledInRow.mp hmem
    have hlt : lay n i ((filledInRow n k i)[0]'(by
        rw [filledInRow_length hk hkn hi hi']; exact hk)) < k := filled_iff.mp hf
    rw [show k % k = 0 from Nat.mod_self k, Nat.add_zero, Nat.mod_eq_of_lt hlt]
  | succ t ih =>
    have ht1 : t + 1 < k := ht
    have hstep := lay_row_getElem_succ hi hi' hk hkn ht1
    rw [hstep]
    have h2 := ih (by omega : t < k)
    rw [h2]
    -- ((L + (k-t)%k)%k + k - 1) %k = (L + (k-(t+1))%k)%k，纯模算术（以 ModEq）
    set L := lay n i ((filledInRow n k i)[0]'(by
      rw [filledInRow_length hk hkn hi hi']; exact hk)) with hLdef
    have key : ((L + (k - t) % k) % k + k - 1) % k = (L + (k - (t + 1)) % k) % k := by
      have hz : (((L + (k - t) % k) % k + k - 1 : Nat) : ZMod k)
          = ((L + (k - (t + 1)) % k : Nat) : ZMod k) := by
        have hk0 : ((k : Nat) : ZMod k) = 0 := by simp
        have hc1 : ((k - t : Nat) : ZMod k) = -(t : ZMod k) := by
          rw [Nat.cast_sub (by omega : t ≤ k), hk0]; ring
        have hc2 : ((k - (t + 1) : Nat) : ZMod k) = -((t : ZMod k) + 1) := by
          rw [Nat.cast_sub (by omega : t + 1 ≤ k), hk0, Nat.cast_add, Nat.cast_one]; ring
        have step1 : (((L + (k - t) % k) % k + k - 1 : Nat) : ZMod k)
            = (((L + (k - t) % k) % k : Nat) : ZMod k) + ((k : Nat) : ZMod k) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ (L + (k - t) % k) % k + k), Nat.cast_add, Nat.cast_one]
        have step2 : (((L + (k - t) % k) % k : Nat) : ZMod k) = (L : ZMod k) + (-(t : ZMod k)) := by
          rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, hc1]
        have step3 : ((L + (k - (t + 1)) % k : Nat) : ZMod k)
            = (L : ZMod k) + (-((t : ZMod k) + 1)) := by
          rw [Nat.cast_add, ZMod.natCast_mod, hc2]
        rw [step1, step2, step3, hk0]
        ring
      have hlt1 : ((L + (k - t) % k) % k + k - 1) % k < k := Nat.mod_lt _ hk
      have hlt2 : (L + (k - (t + 1)) % k) % k < k := Nat.mod_lt _ hk
      have key2 : (((L + (k - t) % k) % k + k - 1) % k : ZMod k)
          = ((L + (k - (t + 1)) % k) % k : ZMod k) := by
        rw [ZMod.natCast_mod, ZMod.natCast_mod]
        exact hz
      have hval : ((((L + (k - t) % k) % k + k - 1) % k : Nat) : ZMod k).val
          = (((L + (k - (t + 1)) % k) % k : Nat) : ZMod k).val := by rw [key2]
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      have e1 : ((L + (k - t) % k) % k + k - 1) % k % k = ((L + (k - t) % k) % k + k - 1) % k :=
        Nat.mod_mod _ _
      have e2 : (L + (k - (t + 1)) % k) % k % k = (L + (k - (t + 1)) % k) % k :=
        Nat.mod_mod _ _
      rw [e1, e2] at hval
      exact hval
    exact key


/-- 模 k 纯算术：((x+k-1)%k+1)%k = x（x < k）。 -/
theorem mod_step_back {x : Nat} (hk : 0 < k) (hx : x < k) :
    ((x + k - 1) % k + 1) % k = x := by
  have h1 : (x + k - 1) % k ≡ x + k - 1 [MOD k] := Nat.mod_modEq _ _
  have h2 : ((x + k - 1) % k + 1) % k ≡ x [MOD k] := by
    calc ((x + k - 1) % k + 1) % k ≡ (x + k - 1) % k + 1 [MOD k] := Nat.mod_modEq _ _
      _ ≡ (x + k - 1) + 1 [MOD k] := h1.add_right 1
      _ ≡ x [MOD k] := by
        have e : x + k - 1 + 1 = x + k := by omega
        rw [e]
        exact Nat.add_mod_right x k
  exact Nat.ModEq.eq_of_lt_of_lt h2 (Nat.mod_lt _ hk) hx

/-- 模 k 纯算术：((x+1)%k+k-1)%k = x（x < k）。 -/
theorem mod_step_back2 {x : Nat} (hk : 0 < k) (hx : x < k) :
    ((x + 1) % k + k - 1) % k = x := by
  have h1 : (x + 1) % k ≡ x + 1 [MOD k] := Nat.mod_modEq _ _
  have h2 : ((x + 1) % k + k - 1) % k ≡ x [MOD k] := by
    have e1 : (x + 1) % k + k - 1 = (x + 1) % k + (k - 1) := by omega
    calc ((x + 1) % k + k - 1) % k ≡ (x + 1) % k + (k - 1) [MOD k] := by
          rw [e1]; exact Nat.mod_modEq _ _
      _ ≡ (x + 1) + (k - 1) [MOD k] := h1.add_right _
      _ ≡ x [MOD k] := by
        have e : x + 1 + (k - 1) = x + k := by omega
        rw [e]
        exact Nat.add_mod_right x k
  exact Nat.ModEq.eq_of_lt_of_lt h2 (Nat.mod_lt _ hk) hx

/-- 模 k 纯算术：((x+1)%k+1)%k = (x+2)%k。 -/
theorem mod_step_fwd2 {x : Nat} (hk : 0 < k) :
    ((x + 1) % k + 1) % k = (x + 2) % k := by
  have h1 : (x + 1) % k ≡ x + 1 [MOD k] := Nat.mod_modEq _ _
  have h2 : ((x + 1) % k + 1) % k ≡ x + 2 [MOD k] :=
    (Nat.mod_modEq _ _).trans (h1.add_right 1)
  have h3 : (x + 2) % k ≡ x + 2 [MOD k] := Nat.mod_modEq _ _
  exact Nat.ModEq.eq_of_lt_of_lt (h2.trans h3.symm) (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)

/-- 行后继层律（完整版，含环绕）：lay(cycSucc row j) = (lay j + k - 1) % k。 -/
theorem rowSucc_lay {i j : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hk : 0 < k) (hkn : k ≤ n) (hf : Filled n k i j)
    (hj : 1 ≤ j) (hj' : j ≤ n) :
    lay n i (cycSucc (filledInRow n k i) j) = (lay n i j + k - 1) % k := by
  classical
  have hn : 0 < n := by omega
  have hlen : (filledInRow n k i).length = k := filledInRow_length hk hkn hi hi'
  have hnd : (filledInRow n k i).Nodup := filledInRow_pairwise.nodup
  have hmem : j ∈ filledInRow n k i := mem_filledInRow.mpr ⟨hj, hj', hf⟩
  have hget : cycSucc (filledInRow n k i) j
      = (filledInRow n k i)[((filledInRow n k i).idxOf j + 1) % k]'(by
        rw [hlen]; exact Nat.mod_lt _ hk) := by
    have h1 : cycSucc (filledInRow n k i) j
        = (filledInRow n k i)[((filledInRow n k i).idxOf j + 1) % (filledInRow n k i).length]'(Nat.mod_lt _
            (show 0 < (filledInRow n k i).length by rw [hlen]; exact hk)) := by
      unfold cycSucc
      exact List.getD_eq_getElem _ _ _
    have hEqIdx : ((filledInRow n k i).idxOf j + 1) % (filledInRow n k i).length
        = ((filledInRow n k i).idxOf j + 1) % k := by rw [hlen]
    rw [h1]
    simp only [hEqIdx]
  set t := (filledInRow n k i).idxOf j with htdef
  have htlen : t < k := by
    have h := List.idxOf_lt_length_iff.mpr hmem
    rw [hlen] at h
    exact h
  have hjEq : j = (filledInRow n k i)[t]'(by rw [hlen]; exact htlen) := by
    have h1 : j = (filledInRow n k i)[(filledInRow n k i).idxOf j]'(by
        have h := List.idxOf_lt_length_iff.mpr hmem
        exact h) := (List.getElem_idxOf (by
        have h := List.idxOf_lt_length_iff.mpr hmem
        exact h)).symm
    have hEqIdx : (filledInRow n k i)[(filledInRow n k i).idxOf j]'(by
        have h := List.idxOf_lt_length_iff.mpr hmem
        exact h)
        = (filledInRow n k i)[t]'(by rw [hlen]; exact htlen) := by
      simp only [htdef]
    exact h1.trans hEqIdx
  have hL0mem : (filledInRow n k i)[0]'(by rw [hlen]; exact hk) ∈ filledInRow n k i :=
    List.getElem_mem _
  obtain ⟨_, _, hf0⟩ := mem_filledInRow.mp hL0mem
  have hlt0 : lay n i ((filledInRow n k i)[0]'(by rw [hlen]; exact hk)) < k :=
    filled_iff.mp hf0
  by_cases hcase : t + 1 < k
  · have hmod : (t + 1) % k = t + 1 := Nat.mod_eq_of_lt hcase
    rw [hget]
    have hEqIdx : (filledInRow n k i)[(t + 1) % k]'(by rw [hlen]; exact Nat.mod_lt _ hk)
        = (filledInRow n k i)[t + 1]'(by rw [hlen]; exact hcase) := by
      simp only [hmod]
    rw [hEqIdx]
    have hstep : lay n i ((filledInRow n k i)[t + 1]'(by rw [hlen]; exact hcase))
        = (lay n i ((filledInRow n k i)[t]'(by rw [hlen]; exact htlen)) + k - 1) % k :=
      lay_row_getElem_succ hi hi' hk hkn hcase
    have hLj : lay n i j
        = lay n i ((filledInRow n k i)[t]'(by rw [hlen]; exact htlen)) := congrArg _ hjEq
    rw [hLj]
    exact hstep
  · have ht0 : t + 1 = k := by omega
    have hmod : (t + 1) % k = 0 := by rw [ht0]; exact Nat.mod_self k
    rw [hget]
    have hEqIdx : (filledInRow n k i)[(t + 1) % k]'(by rw [hlen]; exact Nat.mod_lt _ hk)
        = (filledInRow n k i)[0]'(by rw [hlen]; exact hk) := by
      simp only [hmod]
    rw [hEqIdx]
    have hchain : lay n i ((filledInRow n k i)[t]'(by rw [hlen]; exact htlen))
        = (lay n i ((filledInRow n k i)[0]'(by rw [hlen]; exact hk)) + (k - t) % k) % k :=
      lay_row_chain hi hi' hk hkn htlen
    have hLj : lay n i j
        = (lay n i ((filledInRow n k i)[0]'(by rw [hlen]; exact hk)) + 1) % k := by
      have hjE : lay n i j
          = lay n i ((filledInRow n k i)[t]'(by rw [hlen]; exact htlen)) := congrArg _ hjEq
      rw [hjE, hchain]
      have e : k - t = 1 := by omega
      rw [e]
      by_cases hk1 : k = 1
      · have h100 : (1 : Nat) % k = 0 := by rw [hk1]
        have h101 : ∀ x : Nat, x % k = 0 := by
          intro x
          rw [hk1]
          omega
        rw [h100, h101, h101]
      · have h1k : (1 : Nat) % k = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1k]
    rw [hLj]
    exact (mod_step_back2 hk hlt0).symm

/-- 行前驱层律（完整版，含环绕）：lay(cycPred row j) = (lay j + 1) % k。
    由后继律 + cycSucc_cycPred 反推 + 纯模算术，无需另行 getElem 前驱版。 -/
theorem rowPred_lay {i j : Nat} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hk : 0 < k) (hkn : k ≤ n) (hf : Filled n k i j)
    (hj : 1 ≤ j) (hj' : j ≤ n) :
    lay n i (cycPred (filledInRow n k i) j) = (lay n i j + 1) % k := by
  classical
  have hn : 0 < n := by omega
  have hlen : (filledInRow n k i).length = k := filledInRow_length hk hkn hi hi'
  have hnd : (filledInRow n k i).Nodup := filledInRow_pairwise.nodup
  have hmem : j ∈ filledInRow n k i := mem_filledInRow.mpr ⟨hj, hj', hf⟩
  set x := cycPred (filledInRow n k i) j with hxdef
  obtain ⟨hxmem, _⟩ := cycPred_spec (by rw [hlen]; exact hk) hnd hmem
  obtain ⟨hx1, hx2, hxf⟩ := mem_filledInRow.mp hxmem
  have hsucc : cycSucc (filledInRow n k i) x = j :=
    cycSucc_cycPred (by rw [hlen]; exact hk) hnd hmem
  have hstep := rowSucc_lay hi hi' hk hkn hxf hx1 hx2
  rw [hsucc] at hstep
  have hLj : lay n i j < k := filled_iff.mp hf
  have hLx : lay n i x < k := filled_iff.mp hxf
  have h1 : lay n i x + k - 1 ≡ lay n i j [MOD k] := by
    rw [hstep]; exact (Nat.mod_modEq _ _).symm
  have h2 : lay n i x + k - 1 + 1 ≡ lay n i j + 1 [MOD k] := h1.add_right 1
  have e : lay n i x + k - 1 + 1 = lay n i x + k := by omega
  rw [e] at h2
  have h3 : lay n i x + k ≡ lay n i x [MOD k] := Nat.add_mod_right _ _
  have h4 : lay n i x ≡ lay n i j + 1 [MOD k] := h3.symm.trans h2
  have h5 : lay n i x ≡ (lay n i j + 1) % k [MOD k] := h4.trans (Nat.mod_modEq _ _).symm
  exact Nat.ModEq.eq_of_lt_of_lt h5 hLx (Nat.mod_lt _ hk)

/-- 行步目标在行 filled 表中。 -/
theorem rowStep_mem {i j : Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hi : 1 ≤ i) (hi' : i ≤ n) (hj : 1 ≤ j) (hj' : j ≤ n)
    (hf : Filled n k i j) :
    rowStep n k (rFromE E) i j ∈ filledInRow n k i := by
  classical
  have hlen : (filledInRow n k i).length = k := filledInRow_length hk hkn hi hi'
  have hmem : j ∈ filledInRow n k i := mem_filledInRow.mpr ⟨hj, hj', hf⟩
  rw [← rowStep_eq]
  by_cases h : (rFromE E) i = -1
  · rw [if_pos h]
    exact (cycPred_spec (by rw [hlen]; exact hk) filledInRow_pairwise.nodup hmem).1
  · rw [if_neg h]
    exact (cycSucc_spec (by rw [hlen]; exact hk) filledInRow_pairwise.nodup hmem).1

/-- moveE 一步保持 filled 与界。 -/
theorem moveE_filled {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) :
    1 ≤ (moveE n k E p).1 ∧ (moveE n k E p).1 ≤ n ∧
    1 ≤ (moveE n k E p).2 ∧ (moveE n k E p).2 ≤ n ∧
    Filled n k (moveE n k E p).1 (moveE n k E p).2 := by
  classical
  have hrowmem := rowStep_mem (E := E) hk hkn h1 h2 h3 h4 hf
  obtain ⟨hj'1, hj'n, hf'⟩ := mem_filledInRow.mp hrowmem
  have hlenC : 0 < (filledInCol n k (rowStep n k (rFromE E) p.1 p.2)).length := by
    rw [filledInCol_length hk hkn hj'1 hj'n]; exact hk
  have hcolmem : cycSucc (filledInCol n k (rowStep n k (rFromE E) p.1 p.2)) p.1
      ∈ filledInCol n k (rowStep n k (rFromE E) p.1 p.2) := by
    have hmem : p.1 ∈ filledInCol n k (rowStep n k (rFromE E) p.1 p.2) :=
      mem_filledInCol.mpr ⟨h1, h2, hf'⟩
    exact (cycSucc_spec hlenC filledInCol_pairwise.nodup hmem).1
  obtain ⟨hi'1, hi'n, hfi'⟩ := mem_filledInCol.mp hcolmem
  rw [moveE_eq]
  exact ⟨hi'1, hi'n, hj'1, hj'n, hfi'⟩

/-- moveE 的行步后继/前驱按 i ∈ E 与否展开。 -/
theorem rowStep_cases {i j : Nat} :
    rowStep n k (rFromE E) i j
      = if i ∈ E then cycPred (filledInRow n k i) j
        else cycSucc (filledInRow n k i) j := by
  rw [← rowStep_eq]
  by_cases hE : i ∈ E
  · rw [if_pos hE]
    have hc : E.contains i = true := List.contains_iff_mem.mpr hE
    have hr : (rFromE E) i = -1 := by unfold rFromE; rw [hc]; rfl
    rw [if_pos hr]
  · rw [if_neg hE]
    have hc : E.contains i = false := by
      cases hcc : E.contains i with
      | true => exact absurd (List.contains_iff_mem.mp hcc) hE
      | false => rfl
    have hr : ¬ ((rFromE E) i = -1) := by
      unfold rFromE; rw [hc]; simp
    rw [if_neg hr]

/-- moveE 一步的层律：i ∈ E 时 lay +2 (mod k)，否则 lay 不变。 -/
theorem step_lay {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) :
    lay n (moveE n k E p).1 (moveE n k E p).2
      = if p.1 ∈ E then (lay n p.1 p.2 + 2) % k else lay n p.1 p.2 := by
  classical
  have hL : lay n p.1 p.2 < k := filled_iff.mp hf
  have hrowmem := rowStep_mem (E := E) hk hkn h1 h2 h3 h4 hf
  obtain ⟨hj'1, hj'n, hf'⟩ := mem_filledInRow.mp hrowmem
  have hcol := colSucc_lay (j := rowStep n k (rFromE E) p.1 p.2) (i := p.1)
    hj'1 hj'n hk hkn hf' h1 h2
  rw [moveE_eq]
  show lay n (cycSucc (filledInCol n k (rowStep n k (rFromE E) p.1 p.2)) p.1)
      (rowStep n k (rFromE E) p.1 p.2) = _
  rw [hcol]
  by_cases hE : p.1 ∈ E
  · rw [if_pos hE, rowStep_cases, if_pos hE]
    rw [rowPred_lay h1 h2 hk hkn hf h3 h4]
    exact mod_step_fwd2 hk
  · rw [if_neg hE, rowStep_cases, if_neg hE]
    rw [rowSucc_lay h1 h2 hk hkn hf h3 h4]
    exact mod_step_back hk hL


/-- 逆步：先列前驱回行，再按该行方向反行步。 -/
def invStep (p : Nat × Nat) : Nat × Nat :=
  let i := cycPred (filledInCol n k p.2) p.1
  (i, if i ∈ E then cycSucc (filledInRow n k i) p.2 else cycPred (filledInRow n k i) p.2)

/-- invStep 是 moveE 在 filled 格上的左逆。 -/
theorem invStep_moveE {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) :
    (invStep (n := n) (k := k) (E := E)) (moveE n k E p) = p := by
  classical
  have hn : 0 < n := by omega
  have hrowmem := rowStep_mem (E := E) hk hkn h1 h2 h3 h4 hf
  obtain ⟨hj'1, hj'n, hf'⟩ := mem_filledInRow.mp hrowmem
  have hlenC : (filledInCol n k (rowStep n k (rFromE E) p.1 p.2)).length = k :=
    filledInCol_length hk hkn hj'1 hj'n
  have hlenR : (filledInRow n k p.1).length = k := filledInRow_length hk hkn h1 h2
  have hmemC : p.1 ∈ filledInCol n k (rowStep n k (rFromE E) p.1 p.2) :=
    mem_filledInCol.mpr ⟨h1, h2, hf'⟩
  have hmemR : p.2 ∈ filledInRow n k p.1 := mem_filledInRow.mpr ⟨h3, h4, hf⟩
  rw [moveE_eq]
  unfold invStep
  simp only []
  have hcol : cycPred (filledInCol n k (rowStep n k (rFromE E) p.1 p.2))
      (cycSucc (filledInCol n k (rowStep n k (rFromE E) p.1 p.2)) p.1) = p.1 :=
    cycPred_cycSucc (by rw [hlenC]; exact hk) filledInCol_pairwise.nodup hmemC
  rw [hcol]
  by_cases hE : p.1 ∈ E
  · rw [if_pos hE]
    have hrow : rowStep n k (rFromE E) p.1 p.2 = cycPred (filledInRow n k p.1) p.2 := by
      rw [rowStep_cases, if_pos hE]
    rw [hrow]
    have hs : cycSucc (filledInRow n k p.1) (cycPred (filledInRow n k p.1) p.2) = p.2 :=
      cycSucc_cycPred (by rw [hlenR]; exact hk) filledInRow_pairwise.nodup hmemR
    rw [hs]
  · rw [if_neg hE]
    have hrow : rowStep n k (rFromE E) p.1 p.2 = cycSucc (filledInRow n k p.1) p.2 := by
      rw [rowStep_cases, if_neg hE]
    rw [hrow]
    have hs : cycPred (filledInRow n k p.1) (cycSucc (filledInRow n k p.1) p.2) = p.2 :=
      cycPred_cycSucc (by rw [hlenR]; exact hk) filledInRow_pairwise.nodup hmemR
    rw [hs]

/-- moveE 是 invStep 在 filled 格上的右逆（invStep 的落点 filled）。 -/
theorem moveE_invStep {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) :
    moveE n k E ((invStep (n := n) (k := k) (E := E)) p) = p := by
  classical
  have hn : 0 < n := by omega
  set j' := p.2 with hj'def
  set i := cycPred (filledInCol n k p.2) p.1 with hidef
  have hlenC : (filledInCol n k p.2).length = k := filledInCol_length hk hkn h3 h4
  have hmemC : p.1 ∈ filledInCol n k p.2 := mem_filledInCol.mpr ⟨h1, h2, hf⟩
  obtain ⟨hmemI, _⟩ := cycPred_spec (by rw [hlenC]; exact hk) filledInCol_pairwise.nodup hmemC
  obtain ⟨hi1, hin, hfi⟩ := mem_filledInCol.mp hmemI
  have hsuccI : cycSucc (filledInCol n k p.2) i = p.1 := by
    rw [hidef]
    exact cycSucc_cycPred (by rw [hlenC]; exact hk) filledInCol_pairwise.nodup hmemC
  have hlenR : (filledInRow n k i).length = k := filledInRow_length hk hkn hi1 hin
  have hmemR : p.2 ∈ filledInRow n k i := mem_filledInRow.mpr ⟨h3, h4, hfi⟩
  have hb : ∀ j, 1 ≤ j → j ≤ n → Filled n k i j → j ∈ filledInRow n k i :=
    fun j hj hj' hjf => mem_filledInRow.mpr ⟨hj, hj', hjf⟩
  rw [moveE_eq]
  show (cycSucc (filledInCol n k (rowStep n k (rFromE E) ((invStep (n := n) (k := k) (E := E)) p).1 ((invStep (n := n) (k := k) (E := E)) p).2))
      ((invStep (n := n) (k := k) (E := E)) p).1,
    rowStep n k (rFromE E) ((invStep (n := n) (k := k) (E := E)) p).1 ((invStep (n := n) (k := k) (E := E)) p).2) = p
  have h1eq : ((invStep (n := n) (k := k) (E := E)) p).1 = i := rfl
  have h2eq : ((invStep (n := n) (k := k) (E := E)) p).2
      = if i ∈ E then cycSucc (filledInRow n k i) p.2 else cycPred (filledInRow n k i) p.2 := rfl
  rw [h1eq, h2eq]
  by_cases hE : i ∈ E
  · rw [if_pos hE]
    have hrow : rowStep n k (rFromE E) i (cycSucc (filledInRow n k i) p.2) = p.2 := by
      rw [rowStep_cases, if_pos hE]
      exact cycPred_cycSucc (by rw [hlenR]; exact hk) filledInRow_pairwise.nodup hmemR
    rw [hrow, hsuccI]
  · rw [if_neg hE]
    have hrow : rowStep n k (rFromE E) i (cycPred (filledInRow n k i) p.2) = p.2 := by
      rw [rowStep_cases, if_neg hE]
      exact cycSucc_cycPred (by rw [hlenR]; exact hk) filledInRow_pairwise.nodup hmemR
    rw [hrow, hsuccI]

/-- filled 格的 Finset。 -/
def filledSet (n k : Nat) : Finset (Nat × Nat) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ filledB n k p.1 p.2)

theorem mem_filledSet {p : Nat × Nat} :
    p ∈ filledSet n k ↔ 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n ∧ Filled n k p.1 p.2 := by
  classical
  simp only [filledSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Filled]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4, hf⟩⟩
    exact ⟨h3, by omega, h4, by omega, hf⟩
  · rintro ⟨h1, h2, h3, h4, hf⟩
    exact ⟨⟨by omega, by omega⟩, by exact ⟨h1, h3, hf⟩⟩

/-- 轨道周期：filled 起点轨道必回归。 -/
theorem orbit_period {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) :
    ∃ P, 0 < P ∧ orbitIter (moveE n k E) P p = p := by
  classical
  have hn : 0 < n := by omega
  have hmem : ∀ t, orbitIter (moveE n k E) t p ∈ filledSet n k := by
    intro t
    induction t with
    | zero =>
      rw [mem_filledSet]; exact ⟨h1, h2, h3, h4, hf⟩
    | succ t ih =>
      obtain ⟨a1, a2, a3, a4, af⟩ := mem_filledSet.mp ih
      rw [orbitIter]
      rw [mem_filledSet]
      exact moveE_filled (E := E) hk hkn a1 a2 a3 a4 af
  have hcard : (Finset.range ((filledSet n k).card + 1)).card
      > (filledSet n k).card := by
    rw [Finset.card_range]; omega
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range ((filledSet n k).card + 1)) (t := filledSet n k)
      (f := fun t => orbitIter (moveE n k E) t p)
      (by simpa using hcard) (fun t _ => hmem t)
  wlog hlt : a < b generalizing a b with H
  · exact H b hb a ha (Ne.symm hab) heq.symm (by omega)
  -- 逆迭代 a 次：orbitIter invStep a (orbitIter mv (a+t) p) = orbitIter mv t p。
  have hinv : ∀ a t : Nat, ∀ q : Nat × Nat,
      1 ≤ q.1 → q.1 ≤ n → 1 ≤ q.2 → q.2 ≤ n → Filled n k q.1 q.2 →
      orbitIter ((invStep (n := n) (k := k) (E := E))) a (orbitIter (moveE n k E) (a + t) q)
        = orbitIter (moveE n k E) t q := by
    intro a
    induction a with
    | zero => intro t q _ _ _ _ _; simp [orbitIter]
    | succ a ih =>
      intro t q h1 h2 h3 h4 hf
      have hmem' : ∀ u, 1 ≤ (orbitIter (moveE n k E) u q).1
          ∧ (orbitIter (moveE n k E) u q).1 ≤ n
          ∧ 1 ≤ (orbitIter (moveE n k E) u q).2
          ∧ (orbitIter (moveE n k E) u q).2 ≤ n
          ∧ Filled n k (orbitIter (moveE n k E) u q).1 (orbitIter (moveE n k E) u q).2 := by
        intro u
        induction u with
        | zero => exact ⟨h1, h2, h3, h4, hf⟩
        | succ u ihu =>
          have hh := moveE_filled (E := E) hk hkn ihu.1 ihu.2.1 ihu.2.2.1 ihu.2.2.2.1 ihu.2.2.2.2
          have hrw : orbitIter (moveE n k E) (u + 1) q
              = moveE n k E (orbitIter (moveE n k E) u q) := rfl
          rw [hrw]
          exact hh
      have hsucc_eq : a + 1 + t = (a + (t + 1)) := by omega
      rw [hsucc_eq]
      show (invStep (n := n) (k := k) (E := E)) (orbitIter (invStep (n := n) (k := k) (E := E)) a (orbitIter (moveE n k E) (a + (t + 1)) q)) = _
      rw [ih (t + 1) q h1 h2 h3 h4 hf]
      have hEq : orbitIter (moveE n k E) (t + 1) q
          = moveE n k E (orbitIter (moveE n k E) t q) := rfl
      rw [hEq]
      have hh := hmem' t
      exact invStep_moveE hk hkn hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
  have hP : orbitIter (moveE n k E) (b - a) p = p := by
    have hb_eq : orbitIter (moveE n k E) b p = orbitIter (moveE n k E) (a + (b - a)) p := by
      congr 1; omega
    have h2 : orbitIter ((invStep (n := n) (k := k) (E := E))) a (orbitIter (moveE n k E) (a + (b - a)) p)
        = orbitIter (moveE n k E) (b - a) p :=
      hinv a (b - a) p h1 h2 h3 h4 hf
    rw [← hb_eq, ← heq] at h2
    have h3 : orbitIter ((invStep (n := n) (k := k) (E := E))) a (orbitIter (moveE n k E) a p) = p := by
      have h2le : p.1 ≤ n := by omega
      have htmp := hinv a 0 p h1 h2le h3 h4 hf
      have h0 : orbitIter (moveE n k E) 0 p = p := rfl
      rw [h0] at htmp
      exact htmp
    rw [h3] at h2
    exact h2.symm
  exact ⟨b - a, by omega, hP⟩

/-- 纯步（i ∉ E、lay ≠ 0）：行列各沿对角 +1（值域环绕）。 -/
theorem pure_step {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) (hL0 : lay n p.1 p.2 ≠ 0) (hE : p.1 ∉ E) :
    (moveE n k E p).1 = (if p.1 < n then p.1 + 1 else 1) ∧
    (moveE n k E p).2 = (if p.2 < n then p.2 + 1 else 1) := by
  classical
  have hn : 0 < n := by omega
  have hL : lay n p.1 p.2 < k := filled_iff.mp hf
  set jc := (if p.2 < n then p.2 + 1 else 1) with hjcdef
  have hjc1 : 1 ≤ jc := by
    rw [hjcdef]; split_ifs <;> omega
  have hjcn : jc ≤ n := by
    rw [hjcdef]; split_ifs <;> omega
  have hrowmem := rowStep_mem (E := E) hk hkn h1 h2 h3 h4 hf
  obtain ⟨hj'1, hj'n, hf'⟩ := mem_filledInRow.mp hrowmem
  have hrow : rowStep n k (rFromE E) p.1 p.2 = cycSucc (filledInRow n k p.1) p.2 := by
    rw [rowStep_cases, if_neg hE]
  have hlayjc : lay n p.1 jc = (lay n p.1 p.2 + k - 1) % k := by
    have hpiece := lay_piecewise h1 h2 hjc1 hjcn
    have hpiece2 := lay_piecewise h1 h2 h3 h4
    have e1 : lay n p.1 p.2 = if p.2 ≤ p.1 then p.1 - p.2 else p.1 + n - p.2 :=
      lay_piecewise h1 h2 h3 h4
    have e2 : lay n p.1 jc = if jc ≤ p.1 then p.1 - jc else p.1 + n - jc :=
      lay_piecewise h1 h2 hjc1 hjcn
    have hmod : (lay n p.1 p.2 + k - 1) % k = lay n p.1 p.2 - 1 := by
      apply Nat.ModEq.eq_of_lt_of_lt _ (Nat.mod_lt _ hk) (by omega)
      calc (lay n p.1 p.2 + k - 1) % k ≡ lay n p.1 p.2 + k - 1 [MOD k] := Nat.mod_modEq _ _
        _ ≡ lay n p.1 p.2 - 1 [MOD k] := by
          have h9 : lay n p.1 p.2 + k - 1 = (lay n p.1 p.2 - 1) + k := by omega
          rw [h9]; exact Nat.add_mod_right _ _
    rw [e1, e2]
    rw [hjcdef]
    rw [e1] at hL0
    have hmod' : ((if p.2 ≤ p.1 then p.1 - p.2 else p.1 + n - p.2) + k - 1) % k
        = (if p.2 ≤ p.1 then p.1 - p.2 else p.1 + n - p.2) - 1 := by
      rw [← e1]
      exact hmod
    rw [hmod']
    split_ifs at hL0 ⊢ <;> omega
  have hj'eq : rowStep n k (rFromE E) p.1 p.2 = jc := by
    have hstep := rowSucc_lay h1 h2 hk hkn hf h3 h4
    rw [← hlayjc] at hstep
    have hLjc : lay n p.1 jc < k := by
      rw [hlayjc]
      exact Nat.mod_lt _ hk
    have hstep2 : lay n p.1 (rowStep n k (rFromE E) p.1 p.2) = lay n p.1 jc := by
      rw [hrow]; exact hstep
    exact lay_row_inj h1 h2 hj'1 hj'n hjc1 hjcn hstep2
  set ic := (if p.1 < n then p.1 + 1 else 1) with hicdef
  have hic1 : 1 ≤ ic := by rw [hicdef]; split_ifs <;> omega
  have hicn : ic ≤ n := by rw [hicdef]; split_ifs <;> omega
  have hlayic : lay n ic jc = lay n p.1 p.2 := by
    have e1 : lay n p.1 p.2 = if p.2 ≤ p.1 then p.1 - p.2 else p.1 + n - p.2 :=
      lay_piecewise h1 h2 h3 h4
    have e2 : lay n ic jc = if jc ≤ ic then ic - jc else ic + n - jc :=
      lay_piecewise hic1 hicn hjc1 hjcn
    rw [e1, e2, hicdef, hjcdef]
    split_ifs <;> omega
  have hcolmem := moveE_filled (E := E) hk hkn h1 h2 h3 h4 hf
  have hlaynew : lay n (moveE n k E p).1 (moveE n k E p).2 = lay n p.1 p.2 := by
    have hs := step_lay (E := E) hk hkn h1 h2 h3 h4 hf
    rw [if_neg hE] at hs
    exact hs
  rw [moveE_eq] at hlaynew
  have hcolname : (moveE n k E p).2 = jc := hj'eq
  have hcolname2 : (moveE n k E p).1
      = cycSucc (filledInCol n k jc) p.1 := by
    rw [moveE_eq]
    show cycSucc (filledInCol n k (rowStep n k (rFromE E) p.1 p.2)) p.1 = _
    rw [hj'eq]
  have hlaynew2 : lay n (moveE n k E p).1 jc = lay n p.1 p.2 := by
    have hs2 : lay n (moveE n k E p).1 (moveE n k E p).2 = lay n p.1 p.2 := by
      have hs := step_lay (E := E) hk hkn h1 h2 h3 h4 hf
      rw [if_neg hE] at hs
      exact hs
    rw [hcolname] at hs2
    exact hs2
  have hcolmem2 : cycSucc (filledInCol n k jc) p.1 ∈ filledInCol n k jc := by
    have hmem : p.1 ∈ filledInCol n k jc := by
      rw [mem_filledInCol]
      exact ⟨h1, h2, hj'eq ▸ hf'⟩
    exact (cycSucc_spec (by rw [filledInCol_length hk hkn hjc1 hjcn]; exact hk)
      filledInCol_pairwise.nodup hmem).1
  obtain ⟨hb1, hb2, _⟩ := mem_filledInCol.mp hcolmem2
  have heq : (moveE n k E p).1 = ic := by
    rw [hcolname2]
    exact lay_col_inj hjc1 hjcn hb1 hb2 hic1 hicn (by
      rw [hcolname2] at hlaynew2
      exact hlaynew2.trans hlayic.symm)
  exact ⟨heq, hcolname⟩


/-- 轨道 filled 保持（∀t）。 -/
theorem orbit_filled {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) (t : Nat) :
    1 ≤ (orbitIter (moveE n k E) t p).1 ∧ (orbitIter (moveE n k E) t p).1 ≤ n ∧
    1 ≤ (orbitIter (moveE n k E) t p).2 ∧ (orbitIter (moveE n k E) t p).2 ≤ n ∧
    Filled n k (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 := by
  induction t with
  | zero => exact ⟨h1, h2, h3, h4, hf⟩
  | succ t ih =>
    have hh := moveE_filled (E := E) hk hkn ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
    have hrw : orbitIter (moveE n k E) (t + 1) p
        = moveE n k E (orbitIter (moveE n k E) t p) := rfl
    rw [hrw]
    exact hh

/-- 轨道上 +2 步计数：行 ∈ E 的步数。 -/
def countPlus (p : Nat × Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => countPlus p t + (if (orbitIter (moveE n k E) t p).1 ∈ E then 1 else 0)

theorem countPlus_succ (p : Nat × Nat) (t : Nat) :
    countPlus (n := n) (k := k) (E := E) p (t + 1)
      = countPlus (n := n) (k := k) (E := E) p t
        + (if (orbitIter (moveE n k E) t p).1 ∈ E then 1 else 0) := rfl

theorem countPlus_mono_step (p : Nat × Nat) (t : Nat) :
    countPlus (n := n) (k := k) (E := E) p t
      ≤ countPlus (n := n) (k := k) (E := E) p (t + 1) := by
  rw [countPlus_succ]; omega

theorem countPlus_le (p : Nat × Nat) {s t : Nat} (h : s ≤ t) :
    countPlus (n := n) (k := k) (E := E) p s
      ≤ countPlus (n := n) (k := k) (E := E) p t := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    rw [this]
  | succ t ih =>
    by_cases hs : s ≤ t
    · exact le_trans (ih hs) (countPlus_mono_step p t)
    · have : s = t + 1 := by omega
      rw [this]

/-- lay 轨道的 ZMod k 演化：lay_t = lay_0 + 2 * (+2 步数)。 -/
theorem lay_orbit_zmod {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) (t : Nat) :
    ((lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 : Nat) : ZMod k)
      = (lay n p.1 p.2 : ZMod k)
        + 2 * ((countPlus (n := n) (k := k) (E := E) p t : Nat) : ZMod k) := by
  induction t with
  | zero =>
    show ((lay n p.1 p.2 : Nat) : ZMod k) = _
    rw [show countPlus (n := n) (k := k) (E := E) p 0 = 0 from rfl]
    simp
  | succ t ih =>
    have hh := orbit_filled (E := E) hk hkn h1 h2 h3 h4 hf t
    have hs := step_lay (E := E) hk hkn hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
    have hrw : orbitIter (moveE n k E) (t + 1) p
        = moveE n k E (orbitIter (moveE n k E) t p) := rfl
    rw [hrw]
    rw [hs]
    rw [countPlus_succ]
    by_cases hE : (orbitIter (moveE n k E) t p).1 ∈ E
    · rw [if_pos hE, if_pos hE] at *
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_one, ih]
      push_cast
      ring
    · rw [if_neg hE, if_neg hE] at *
      rw [ih]
      push_cast
      ring

/-- k 奇 → 2 在 ZMod k 是单位。 -/
theorem isUnit_two_zmod (hkodd : k % 2 = 1) : IsUnit (2 : ZMod k) := by
  have hcop : Nat.Coprime 2 k := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    rintro ⟨m, hm⟩
    omega
  have h := (ZMod.isUnit_iff_coprime 2 k).mpr hcop
  have h2 : ((2 : Nat) : ZMod k) = (2 : ZMod k) := by norm_cast
  rwa [h2] at h

/-- 一圈计数：2*c(P)=0 于 ZMod k → k ∣ c(P)（k 奇）。 -/
theorem dvd_countPlus_period {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hkodd : k % 2 = 1) (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) {P : Nat} (hP : orbitIter (moveE n k E) P p = p) :
    k ∣ countPlus (n := n) (k := k) (E := E) p P := by
  have hz := lay_orbit_zmod (E := E) hk hkn h1 h2 h3 h4 hf P
  rw [hP] at hz
  have h20 : (2 : ZMod k) * ((countPlus (n := n) (k := k) (E := E) p P : Nat) : ZMod k) = 0 := by
    have h := hz
    have h2 : (lay n p.1 p.2 : ZMod k)
        + 2 * ((countPlus (n := n) (k := k) (E := E) p P : Nat) : ZMod k)
        = (lay n p.1 p.2 : ZMod k) := h.symm
    exact add_eq_left.mp h2
  have hc0 : ((countPlus (n := n) (k := k) (E := E) p P : Nat) : ZMod k) = 0 := by
    have hu := isUnit_two_zmod (k := k) hkodd
    exact (hu.mul_right_eq_zero).mp h20
  have hmodeq : countPlus (n := n) (k := k) (E := E) p P ≡ 0 [MOD k] := by
    have hc0' : ((countPlus (n := n) (k := k) (E := E) p P : Nat) : ZMod k)
        = ((0 : Nat) : ZMod k) := by simpa using hc0
    exact (ZMod.natCast_eq_natCast_iff _ _ k).mp hc0'
  have hmod0 : countPlus (n := n) (k := k) (E := E) p P % k = 0 := by
    have := hmodeq
    rwa [Nat.ModEq] at this
  exact Nat.dvd_of_mod_eq_zero hmod0


/-- 纯行公式的 next 步进：next(((x % n) + 1)) = ((x + 1) % n) + 1。 -/
theorem next_mod {x : Nat} (hn : 0 < n) :
    (if ((x % n) + 1) < n then ((x % n) + 1) + 1 else 1) = ((x + 1) % n) + 1 := by
  have h1 : (x + 1) % n = ((x % n) + 1) % n := (Nat.mod_add_mod x n 1).symm
  by_cases hc : (x % n) + 1 < n
  · rw [if_pos hc, h1, Nat.mod_eq_of_lt hc]
  · rw [if_neg hc]
    have h2 : x % n + 1 = n := by
      have hlt : x % n < n := Nat.mod_lt x hn
      omega
    rw [h1, h2, Nat.mod_self]

/-- forward：（纯行公式或计数 + ZMod 单位）轨道上有对角点，且步数 ≤ 周期 P。 -/
theorem forward_diag {p : Nat × Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hkodd : k % 2 = 1) (hEsub : ∀ e ∈ E, 1 ≤ e ∧ e ≤ n)
    (hEne : E ≠ []) (h1 : 1 ≤ p.1) (h2 : p.1 ≤ n) (h3 : 1 ≤ p.2) (h4 : p.2 ≤ n)
    (hf : Filled n k p.1 p.2) :
    ∃ P a, 0 < P ∧ a ≤ P ∧ orbitIter (moveE n k E) P p = p ∧
      1 ≤ (orbitIter (moveE n k E) a p).1 ∧ (orbitIter (moveE n k E) a p).1 ≤ n ∧
      orbitIter (moveE n k E) a p
        = ((orbitIter (moveE n k E) a p).1, (orbitIter (moveE n k E) a p).1) := by
  classical
  have hn : 0 < n := by omega
  have hne : NeZero k := ⟨by omega⟩
  obtain ⟨P, hPpos, hP⟩ := orbit_period (E := E) hk hkn h1 h2 h3 h4 hf
  -- lay p = 0 时 a = 0。
  by_cases hL0 : lay n p.1 p.2 = 0
  · refine ⟨P, 0, hPpos, by omega, hP, h1, h2, ?_⟩
    show p = (p.1, p.1)
    have heq : p.1 = p.2 := (lay_eq_zero_iff h1 h2 h3 h4).mp hL0
    cases p with
    | mk a b =>
      simp only [] at heq
      rw [heq]
  -- 计数 c(P)：k ∣ c(P)。
  have hdvd := dvd_countPlus_period (E := E) hk hkn hkodd h1 h2 h3 h4 hf hP
  by_cases hc0 : countPlus (n := n) (k := k) (E := E) p P = 0
  · -- c(P) = 0 分支：纯步行遍历，必须到达 E 行，矛盾。
    exfalso
    -- ∀t，行_t ∉ E：t 折回 P 内。
    have hrow_notin : ∀ t, (orbitIter (moveE n k E) t p).1 ∉ E := by
      intro t
      -- orbit t = orbit (t % P) 经 orbit_add 与周期（归纳 quotient）。
      have hfold : ∀ q r, orbitIter (moveE n k E) (q * P + r) p
          = orbitIter (moveE n k E) r p := by
        intro q
        induction q with
        | zero => intro r; simp
        | succ q ih =>
          intro r
          have e : (q + 1) * P + r = (q * P + r) + P := by ring
          rw [e, orbit_add, ih r]
          have e2 : orbitIter (moveE n k E) P (orbitIter (moveE n k E) r p)
              = orbitIter (moveE n k E) r p := by
            have hper : ∀ u, orbitIter (moveE n k E) P u = u → True := fun _ _ => trivial
            -- 由 orbit P p = p 与 invStep 迭代得 orbit P 作用于整条轨道每点。
            obtain ⟨P', hP'pos, hP'⟩ : ∃ P', orbitIter (moveE n k E) P' p = p ∧ P' = P :=
              ⟨P, hP, rfl⟩
            -- 直接：orbit (r+P) p = orbit P (orbit r p) = orbit r p，因为 orbit (P+r) p = orbit (r+P) p 且
            -- orbit P+r 经 orbit_add 亦等于 orbit r (orbit P p)。两路相等。
            have h1e : orbitIter (moveE n k E) (P + r) p
                = orbitIter (moveE n k E) r (orbitIter (moveE n k E) P p) := orbit_add _ _ _ _
            have h2e : orbitIter (moveE n k E) (r + P) p
                = orbitIter (moveE n k E) P (orbitIter (moveE n k E) r p) := orbit_add _ _ _ _
            have h3e : P + r = r + P := by omega
            rw [hP] at h1e
            rw [h3e] at h1e
            rw [h1e] at h2e
            exact h2e.symm
          exact e2
      have ht : t = (t / P) * P + t % P := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t P).symm
      have hfold_t : orbitIter (moveE n k E) t p
          = orbitIter (moveE n k E) (t % P) p := by
        conv_lhs => rw [ht]
        exact hfold (t / P) (t % P)
      rw [hfold_t]
      -- r = t % P ≤ P，c(r) = 0 → 行_r ∉ E（r < P 时行_r 项为 0；r=P 不可能因 r<P）。
      have hrP : t % P < P := Nat.mod_lt t hPpos
      have hcr : countPlus (n := n) (k := k) (E := E) p (t % P) = 0 := by
        have hle := countPlus_le (n := n) (k := k) (E := E) (p := p) (s := t % P) (t := P) (by omega)
        rw [hc0] at hle
        exact Nat.le_zero.mp hle
      have hstep0 : (if (orbitIter (moveE n k E) (t % P) p).1 ∈ E then 1 else 0) = 0 := by
        have h1' := countPlus_succ (n := n) (k := k) (E := E) p (t % P)
        rw [hcr] at h1'
        have hle := countPlus_le (n := n) (k := k) (E := E) (p := p) (s := t % P + 1) (t := P) (by omega)
        rw [hc0] at hle
        have h2' : countPlus (n := n) (k := k) (E := E) p (t % P + 1) = 0 :=
          Nat.le_zero.mp hle
        rw [h2'] at h1'
        omega
      by_contra hmem
      rw [if_pos hmem] at hstep0
      exact absurd hstep0 (by decide)
    -- lay 恒定且纯步行公式。
    have hlay_const : ∀ t, lay n (orbitIter (moveE n k E) t p).1
        (orbitIter (moveE n k E) t p).2 = lay n p.1 p.2 := by
      intro t
      have hz := lay_orbit_zmod (E := E) hk hkn h1 h2 h3 h4 hf t
      have hct : countPlus (n := n) (k := k) (E := E) p t = 0 := by
        -- t 折回：countPlus t 的项与 orbit t %P 的行相同？计数与轨道点不直接对应；
        -- 但 c(t) 中每项 = 对应 u 的行是否 ∈E；hrow_notin 给每项 0，故 c(t)=0 归纳。
        clear hz
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [countPlus_succ, ih, if_neg (hrow_notin t), Nat.add_zero]
      rw [hct] at hz
      have hlt : lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 < k := by
        have hh := orbit_filled (E := E) hk hkn h1 h2 h3 h4 hf t
        exact filled_iff.mp hh.2.2.2.2
      have hL0lt : lay n p.1 p.2 < k := filled_iff.mp hf
      have hcast : ((lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 : Nat) : ZMod k)
          = ((lay n p.1 p.2 : Nat) : ZMod k) := by
        rw [hz]; simp
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      have e1 : lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 % k
          = lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 :=
        Nat.mod_eq_of_lt hlt
      have e2 : lay n p.1 p.2 % k = lay n p.1 p.2 := Nat.mod_eq_of_lt hL0lt
      rw [e1, e2] at hval
      exact hval
    have hrow_formula : ∀ t, (orbitIter (moveE n k E) t p).1 = ((p.1 - 1 + t) % n) + 1 := by
      intro t
      induction t with
      | zero =>
        show p.1 = ((p.1 - 1 + 0) % n) + 1
        have hlt : p.1 - 1 < n := by omega
        rw [show p.1 - 1 + 0 = p.1 - 1 from by omega, Nat.mod_eq_of_lt hlt]
        omega
      | succ t ih =>
        have hh := orbit_filled (E := E) hk hkn h1 h2 h3 h4 hf t
        have hps := pure_step (E := E) hk hkn hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
          (by rw [hlay_const t]; exact hL0) (hrow_notin t)
        have hrw : orbitIter (moveE n k E) (t + 1) p
            = moveE n k E (orbitIter (moveE n k E) t p) := rfl
        rw [hrw]
        rw [hps.1]
        have hnext : (if (orbitIter (moveE n k E) t p).1 < n
            then (orbitIter (moveE n k E) t p).1 + 1 else 1)
            = ((p.1 - 1 + (t + 1)) % n) + 1 := by
          rw [ih]
          have e : p.1 - 1 + (t + 1) = (p.1 - 1 + t) + 1 := by omega
          rw [e, ← next_mod (n := n) hn]
        exact hnext
    -- 取 e ∈ E 到达行，矛盾。
    obtain ⟨e, he⟩ : ∃ e, e ∈ E := by
      cases hE2 : E with
      | nil => exact absurd hE2 hEne
      | cons a _ => exact ⟨a, by simp [hE2]⟩
    obtain ⟨he1, hen⟩ := hEsub e he
    have hreach := hrow_formula (e + n - p.1)
    rw [show p.1 - 1 + (e + n - p.1) = e - 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show e - 1 < n by omega), Nat.sub_add_cancel he1] at hreach
    exact hrow_notin (e + n - p.1) (by rw [hreach]; exact he)
  · -- c(P) ≥ k 分支：选 r0 使 lay + 2r0 ≡ 0，取计数达到 r0 的最小 t。
    have hcP_pos : 0 < countPlus (n := n) (k := k) (E := E) p P := Nat.pos_of_ne_zero hc0
    have hcPk : k ≤ countPlus (n := n) (k := k) (E := E) p P := by
      exact Nat.le_of_dvd hcP_pos hdvd
    -- r0 ∈ [0,k)，2r0 ≡ -lay p。
    obtain ⟨w, hw⟩ := isUnit_two_zmod hkodd
    let u : ZMod k := ↑(w⁻¹) * -(lay n p.1 p.2 : ZMod k)
    have hu : 2 * u = -(lay n p.1 p.2 : ZMod k) := by
      unfold u
      rw [← hw, ← mul_assoc, Units.mul_inv, one_mul]
    let r0 := u.val
    have hr0lt : r0 < k := ZMod.val_lt u
    have hr0cast : ((r0 : Nat) : ZMod k) = u := by simp [r0]
    have hex : ∃ t, r0 ≤ countPlus (n := n) (k := k) (E := E) p t := by
      refine ⟨P, ?_⟩
      omega
    set t := Nat.find hex with htdef
    have ht_spec : r0 ≤ countPlus (n := n) (k := k) (E := E) p t := Nat.find_spec hex
    have ht_le_P : t ≤ P := Nat.find_min' hex (show r0 ≤ countPlus (n := n) (k := k) (E := E) p P by omega)
    have ht_eq : countPlus (n := n) (k := k) (E := E) p t = r0 := by
      apply le_antisymm _ ht_spec
      cases ht : t with
      | zero => exact Nat.zero_le _
      | succ s =>
        have hmin : ¬ r0 ≤ countPlus (n := n) (k := k) (E := E) p s :=
          Nat.find_min hex (show s < t by omega)
        rw [countPlus_succ]
        split <;> omega
    -- lay_t cast = 0 → lay_t = 0 → 对角。
    have hz := lay_orbit_zmod (E := E) hk hkn h1 h2 h3 h4 hf t
    rw [ht_eq, hr0cast, hu] at hz
    have hlay0t : lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 = 0 := by
      have hh := orbit_filled (E := E) hk hkn h1 h2 h3 h4 hf t
      have hlt : lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 < k :=
        filled_iff.mp hh.2.2.2.2
      have hcast0 : ((lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 : Nat) : ZMod k) = 0 := by
        rw [hz]
        simp
      have hval := congrArg ZMod.val hcast0
      rw [ZMod.val_natCast] at hval
      have e1 : lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 % k
          = lay n (orbitIter (moveE n k E) t p).1 (orbitIter (moveE n k E) t p).2 :=
        Nat.mod_eq_of_lt hlt
      rw [e1] at hval
      have h0val : (0 : ZMod k).val = 0 := by simp
      rw [h0val] at hval
      exact hval
    have hh := orbit_filled (E := E) hk hkn h1 h2 h3 h4 hf t
    have heq : (orbitIter (moveE n k E) t p).1 = (orbitIter (moveE n k E) t p).2 :=
      (lay_eq_zero_iff hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1).mp hlay0t
    refine ⟨P, t, hPpos, ht_le_P, hP, hh.1, hh.2.1, ?_⟩
    exact Prod.ext rfl heq.symm

/-- Meets 主定理：E 非空、k 奇（含 k=205 情形）。 -/
theorem meets_proved (hkn : k ≤ n) (hkodd : k % 2 = 1)
    (hEsub : ∀ e ∈ E, 1 ≤ e ∧ e ≤ n) (hEne : E ≠ []) :
    Meets n k E := by
  classical
  intro i j hi hi' hj hj' hf
  have hk : 0 < k := by omega
  obtain ⟨P, a, hPpos, haP, hPp, hd1, hdn, hdiag⟩ :=
    forward_diag (p := (i,j)) (E := E) hk hkn hkodd hEsub hEne hi hi' hj hj' hf
  set d := (orbitIter (moveE n k E) a (i, j)).1 with hddef
  have hPeq : orbitIter (moveE n k E) P (i, j)
      = orbitIter (moveE n k E) (P - a) (d, d) := by
    have h1 : orbitIter (moveE n k E) (a + (P - a)) (i, j)
        = orbitIter (moveE n k E) (P - a) (orbitIter (moveE n k E) a (i, j)) :=
      orbit_add _ _ _ _
    have h2 : a + (P - a) = P := by omega
    rw [h2, hdiag] at h1
    exact h1
  rw [hPp] at hPeq
  exact ⟨d, a, P - a, hd1, hdn, hdiag, hPeq.symm⟩

/-- k=205 特例。 -/
theorem meets_205 {n : Nat} (hkn : 205 ≤ n) (hEsub : ∀ e ∈ (E : List Nat), 1 ≤ e ∧ e ≤ n)
    (hEne : E ≠ []) : Meets n 205 E :=
  @meets_proved n 205 E hkn (by decide) hEsub hEne

/-- 推论：Meets + ReturnLaw → SolvesE ↔ Single。 -/
theorem solves_iff_single (hk : 0 < k) (hkn : k ≤ n) (hkodd : k % 2 = 1)
    (hEsub : ∀ e ∈ E, 1 ≤ e ∧ e ≤ n) (hEne : E ≠ [])
    (law : ReturnLaw n k E) :
    SolvesE n k E ↔ Single n (reduced n k E) :=
  reduction hk law (meets_proved hkn hkodd hEsub hEne)

end Crazy205Spec

#print axioms Crazy205Spec.meets_proved
#print axioms Crazy205Spec.meets_205
#print axioms Crazy205Spec.solves_iff_single
#print axioms Crazy205Spec.forward_diag
#print axioms Crazy205Spec.orbit_period
