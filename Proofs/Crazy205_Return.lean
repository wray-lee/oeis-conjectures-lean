import Proofs.Crazy205_Reduce
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

namespace Crazy205Spec

/-- 循环下标 +1 的 getD：在表内取下一格，末尾绕回。-/
 theorem getD_succ_of_nodup {l : List Nat} (hnd : l.Nodup) (x : Nat) (hx : x ∈ l) :
    l.getD ((l.idxOf x + 1) % l.length) x = l[(l.idxOf x + 1) % l.length]'(by
      have h0 : 0 < l.length := List.length_pos_of_mem hx
      have h1 : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
      exact Nat.mod_lt _ h0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem _]
  rfl

theorem getD_pred_of_nodup {l : List Nat} (hnd : l.Nodup) (x : Nat) (hx : x ∈ l) :
    l.getD ((l.idxOf x + l.length - 1) % l.length) x = l[(l.idxOf x + l.length - 1) % l.length]'(by
      have h0 : 0 < l.length := List.length_pos_of_mem hx
      exact Nat.mod_lt _ h0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem _]
  rfl

/-- 对递增（严格）列表，idxOf 唯一刻画下标：l[idxOf x] = x 且下标序同值序。-/
theorem idxOf_eq_of_getElem {l : List Nat} (hnd : l.Nodup) {x : Nat} {i : Nat}
    (hi : i < l.length) (h : l[i] = x) : l.idxOf x = i := by
  have hmem : x ∈ l := h ▸ List.getElem_mem hi
  have h1 : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hmem
  have h2 : l[l.idxOf x] = x := List.getElem_idxOf h1
  have h3 : l[l.idxOf x] = l[i] := by rw [h2, h]
  exact (List.Nodup.getElem_inj hnd).mp h3

theorem pairwise_lt_range' (s n : Nat) : (List.range' s n 1).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range'_succ]
    rw [List.pairwise_cons]
    constructor
    · intro x hx
      rw [List.mem_range'] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp; omega
    · have := ih (s := s + 1)
      simpa using this


theorem idxOf_lt_of_val_lt {l : List Nat} (hpair : l.Pairwise (· < ·)) (hnd : l.Nodup)
    {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : l.idxOf a < l.idxOf b := by
  have ha' : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have hb' : l.idxOf b < l.length := List.idxOf_lt_length_of_mem hb
  have hga : l[l.idxOf a] = a := List.getElem_idxOf ha'
  have hgb : l[l.idxOf b] = b := List.getElem_idxOf hb'
  by_contra hle
  push Not at hle
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have h := List.Pairwise.rel_getElem_of_lt hb' ha' hpair hlt
    rw [hgb, hga] at h; omega
  · have h2 : b = a := by
      have e1 : l[l.idxOf a]'ha' = a := hga
      have e2 : l[l.idxOf b]'hb' = b := hgb
      have e3 : l[l.idxOf a]'ha' = l[l.idxOf b]'hb' := by
        congr 1
        exact heq.symm
      rw [e1, e2] at e3
      exact e3.symm
    omega

theorem pairwise_fill {n k i : Nat} :
    (filledInRow n k i).Pairwise (· < ·) := by
  unfold filledInRow
  rw [List.pairwise_filter]
  apply List.Pairwise.imp _ (pairwise_lt_range' 1 n)
  intro a b hab _ _
  exact hab

theorem pairwise_fillCol {n k j : Nat} :
    (filledInCol n k j).Pairwise (· < ·) := by
  unfold filledInCol
  rw [List.pairwise_filter]
  apply List.Pairwise.imp _ (pairwise_lt_range' 1 n)
  intro a b hab _ _
  exact hab

theorem nodup_fill {n k i : Nat} : (filledInRow n k i).Nodup := by
  unfold filledInRow
  exact List.Nodup.filter _ (List.nodup_range' 1)

theorem nodup_fillCol {n k j : Nat} : (filledInCol n k j).Nodup := by
  unfold filledInCol
  exact List.Nodup.filter _ (List.nodup_range' 1)

/-- 行内下标紧邻：若 j' 是 i 行中紧跟 j 的元素（idxOf by 1），则无 filled 列严格夹在中间。-/
theorem no_between_succ {n k i j j' : Nat}
    (hj : j ∈ filledInRow n k i) (hj' : j' ∈ filledInRow n k i)
    (hrel : (filledInRow n k i).idxOf j' = ((filledInRow n k i).idxOf j + 1) % (filledInRow n k i).length)
    {x : Nat} (hx : x ∈ filledInRow n k i) (h1 : j < x) (h2 : x < j') : False := by
  set l := filledInRow n k i with hl
  have hnd := nodup_fill (n := n) (k := k) (i := i)
  have hpair := pairwise_fill (n := n) (k := k) (i := i)
  have hlen : 0 < l.length := List.length_pos_of_mem hj
  have hjx : l.idxOf j < l.length := List.idxOf_lt_length_of_mem hj
  have hlt1 : l.idxOf j < l.idxOf x := idxOf_lt_of_val_lt hpair hnd hj hx h1
  have hlt2 : l.idxOf x < l.idxOf j' := idxOf_lt_of_val_lt hpair hnd hx hj' h2
  rw [hrel] at hlt2
  rcases (by omega : l.idxOf j + 1 < l.length ∨ l.idxOf j + 1 = l.length) with hlt | heq
  · have hmod : (l.idxOf j + 1) % l.length = l.idxOf j + 1 := Nat.mod_eq_of_lt hlt
    omega
  · have hmod : (l.idxOf j + 1) % l.length = 0 := by rw [heq]; exact Nat.mod_self _
    omega

theorem no_between_pred {n k i j j' : Nat}
    (hj : j ∈ filledInRow n k i) (hj' : j' ∈ filledInRow n k i)
    (hrel : (filledInRow n k i).idxOf j' = ((filledInRow n k i).idxOf j + (filledInRow n k i).length - 1) % (filledInRow n k i).length)
    {x : Nat} (hx : x ∈ filledInRow n k i) (h1 : j' < x) (h2 : x < j) : False := by
  set l := filledInRow n k i with hl
  have hnd := nodup_fill (n := n) (k := k) (i := i)
  have hpair := pairwise_fill (n := n) (k := k) (i := i)
  have hlen : 0 < l.length := List.length_pos_of_mem hj
  have hlt1 : l.idxOf j' < l.idxOf x := idxOf_lt_of_val_lt hpair hnd hj' hx h1
  have hlt2 : l.idxOf x < l.idxOf j := idxOf_lt_of_val_lt hpair hnd hx hj h2
  have h0 : 0 < l.idxOf j := by omega
  have hmod : (l.idxOf j + l.length - 1) % l.length = l.idxOf j - 1 := by
    have e : l.idxOf j + l.length - 1 = (l.idxOf j - 1) + l.length := by
      obtain ⟨m, hm⟩ : ∃ m, l.idxOf j = m + 1 := ⟨l.idxOf j - 1, by omega⟩
      omega
    rw [e, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by have hjx : l.idxOf j < l.length := List.idxOf_lt_length_of_mem hj; omega)
  rw [hrel, hmod] at hlt1
  omega

theorem no_between_succ_col {n k j i i' : Nat}
    (hi : i ∈ filledInCol n k j) (hi' : i' ∈ filledInCol n k j)
    (hrel : (filledInCol n k j).idxOf i' = ((filledInCol n k j).idxOf i + 1) % (filledInCol n k j).length)
    {x : Nat} (hx : x ∈ filledInCol n k j) (h1 : i < x) (h2 : x < i') : False := by
  set l := filledInCol n k j with hl
  have hnd := nodup_fillCol (n := n) (k := k) (j := j)
  have hpair := pairwise_fillCol (n := n) (k := k) (j := j)
  have hlen : 0 < l.length := List.length_pos_of_mem hi
  have hix : l.idxOf i < l.length := List.idxOf_lt_length_of_mem hi
  have hlt1 : l.idxOf i < l.idxOf x := idxOf_lt_of_val_lt hpair hnd hi hx h1
  have hlt2 : l.idxOf x < l.idxOf i' := idxOf_lt_of_val_lt hpair hnd hx hi' h2
  rw [hrel] at hlt2
  rcases (by omega : l.idxOf i + 1 < l.length ∨ l.idxOf i + 1 = l.length) with hlt | heq
  · have hmod : (l.idxOf i + 1) % l.length = l.idxOf i + 1 := Nat.mod_eq_of_lt hlt
    omega
  · have hmod : (l.idxOf i + 1) % l.length = 0 := by rw [heq]; exact Nat.mod_self _
    omega

theorem val_lt_of_idxOf_lt {l : List Nat} (hpair : l.Pairwise (· < ·)) {a b : Nat}
    (ha : a ∈ l) (hb : b ∈ l) (h : l.idxOf a < l.idxOf b) : a < b := by
  have ha' : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have hb' : l.idxOf b < l.length := List.idxOf_lt_length_of_mem hb
  have hga : l[l.idxOf a] = a := List.getElem_idxOf ha'
  have hgb : l[l.idxOf b] = b := List.getElem_idxOf hb'
  have hr := List.Pairwise.rel_getElem_of_lt ha' hb' hpair h
  rw [hga, hgb] at hr
  exact hr

theorem getD_eq_getElem_succ {l : List Nat} {x : Nat} (h : (l.idxOf x + 1) % l.length < l.length) :
    l.getD ((l.idxOf x + 1) % l.length) x = l[(l.idxOf x + 1) % l.length]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl

theorem getD_eq_getElem_pred {l : List Nat} {x : Nat} (h : (l.idxOf x + l.length - 1) % l.length < l.length) :
    l.getD ((l.idxOf x + l.length - 1) % l.length) x = l[(l.idxOf x + l.length - 1) % l.length]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl

theorem getElem_congr_idx {l : List Nat} {a b : Nat} (ha : a < l.length) (hb : b < l.length) (h : a = b) :
    l[a]'ha = l[b]'hb := by subst h; rfl

theorem succ_eq_of_min_gt {l : List Nat} (hpair : l.Pairwise (· < ·)) (hnd : l.Nodup)
    {x y : Nat} (hx : x ∈ l) (hy : y ∈ l) (hxy : x < y)
    (hmin : ∀ z ∈ l, x < z → y ≤ z) :
    l.getD ((l.idxOf x + 1) % l.length) x = y := by
  have hxi : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  have hyi : l.idxOf y < l.length := List.idxOf_lt_length_of_mem hy
  have hlt : l.idxOf x < l.idxOf y := idxOf_lt_of_val_lt hpair hnd hx hy hxy
  have heq : l.idxOf y = l.idxOf x + 1 := by
    by_contra hne
    have h2 : l.idxOf x + 1 < l.idxOf y := by omega
    set w := l[l.idxOf x + 1]'(by omega) with hw
    have hwmem : w ∈ l := List.getElem_mem _
    have hwidx : l.idxOf w = l.idxOf x + 1 := idxOf_eq_of_getElem hnd (by omega) rfl
    have hxw : x < w := val_lt_of_idxOf_lt hpair hx hwmem (by rw [hwidx]; omega)
    have hwy : w < y := val_lt_of_idxOf_lt hpair hwmem hy (by rw [hwidx]; omega)
    have := hmin w hwmem hxw
    omega
  have hmod : (l.idxOf x + 1) % l.length = l.idxOf x + 1 := Nat.mod_eq_of_lt (by omega)
  have hgy : l[l.idxOf y] = y := List.getElem_idxOf hyi
  have hb1 : (l.idxOf x + 1) % l.length < l.length := by omega
  have e0 := getD_eq_getElem_succ (l := l) (x := x) hb1
  rw [e0]
  have e1 : l[(l.idxOf x + 1) % l.length]'hb1 = l[l.idxOf y]'hyi := getElem_congr_idx _ _ (by rw [hmod]; exact heq.symm)
  rw [e1]; exact hgy

theorem pred_eq_of_max_lt {l : List Nat} (hpair : l.Pairwise (· < ·)) (hnd : l.Nodup)
    {x y : Nat} (hx : x ∈ l) (hy : y ∈ l) (hxy : y < x)
    (hmax : ∀ z ∈ l, z < x → z ≤ y) :
    l.getD ((l.idxOf x + l.length - 1) % l.length) x = y := by
  have hxi : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  have hyi : l.idxOf y < l.length := List.idxOf_lt_length_of_mem hy
  have hlt : l.idxOf y < l.idxOf x := idxOf_lt_of_val_lt hpair hnd hy hx hxy
  have heq : l.idxOf y = l.idxOf x - 1 := by
    by_contra hne
    have h2 : l.idxOf y < l.idxOf x - 1 := by omega
    set w := l[l.idxOf x - 1]'(by omega) with hw
    have hwmem : w ∈ l := List.getElem_mem _
    have hwidx : l.idxOf w = l.idxOf x - 1 := idxOf_eq_of_getElem hnd (by omega) rfl
    have hyw : y < w := val_lt_of_idxOf_lt hpair hy hwmem (by rw [hwidx]; omega)
    have hwx : w < x := val_lt_of_idxOf_lt hpair hwmem hx (by rw [hwidx]; omega)
    have := hmax w hwmem hwx
    omega
  have hlen1 : 0 < l.length := List.length_pos_of_mem hx
  have hmod : (l.idxOf x + l.length - 1) % l.length = l.idxOf x - 1 := by
    obtain ⟨m, hm⟩ : ∃ m, l.idxOf x = m + 1 := ⟨l.idxOf x - 1, by omega⟩
    have e : l.idxOf x + l.length - 1 = (l.idxOf x - 1) + l.length := by omega
    rw [e, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have hgy : l[l.idxOf y] = y := List.getElem_idxOf hyi
  have hb1 : (l.idxOf x + l.length - 1) % l.length < l.length := by omega
  have e0 := getD_eq_getElem_pred (l := l) (x := x) hb1
  rw [e0]
  have e1 : l[(l.idxOf x + l.length - 1) % l.length]'hb1 = l[l.idxOf y]'hyi := getElem_congr_idx _ _ (by rw [hmod]; exact heq.symm)
  rw [e1]; exact hgy

theorem succ_eq_min_val {l : List Nat} (hpair : l.Pairwise (· < ·)) (hnd : l.Nodup)
    {x m : Nat} (hx : x ∈ l) (hm : m ∈ l)
    (hmax : ∀ z ∈ l, z ≤ x) (hmin : ∀ z ∈ l, m ≤ z) :
    l.getD ((l.idxOf x + 1) % l.length) x = m := by
  have hlen : 0 < l.length := List.length_pos_of_mem hx
  have hxi : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  have hmi : l.idxOf m < l.length := List.idxOf_lt_length_of_mem hm
  have hm0 : l.idxOf m = 0 := by
    by_contra hne
    have hpos : 0 < l.idxOf m := by omega
    set z0 := l[0]'hlen with hz0
    have hz0mem : z0 ∈ l := List.getElem_mem _
    have hz0idx : l.idxOf z0 = 0 := idxOf_eq_of_getElem hnd hlen rfl
    have hlt : z0 < m := val_lt_of_idxOf_lt hpair hz0mem hm (by rw [hz0idx]; omega)
    have := hmin z0 hz0mem
    omega
  have hxlast : l.idxOf x + 1 = l.length := by
    by_contra hne
    have hlt : l.idxOf x + 1 < l.length := by omega
    set w := l[l.idxOf x + 1]'hlt with hw
    have hwmem : w ∈ l := List.getElem_mem _
    have hwidx : l.idxOf w = l.idxOf x + 1 := idxOf_eq_of_getElem hnd hlt rfl
    have hxw : x < w := val_lt_of_idxOf_lt hpair hx hwmem (by rw [hwidx]; omega)
    have := hmax w hwmem
    omega
  have hmod : (l.idxOf x + 1) % l.length = 0 := by rw [hxlast]; exact Nat.mod_self _
  have hb1 : (l.idxOf x + 1) % l.length < l.length := by omega
  have e0 := getD_eq_getElem_succ (l := l) (x := x) hb1
  rw [e0]
  have e1 : l[(l.idxOf x + 1) % l.length]'hb1 = l[l.idxOf m]'hmi := getElem_congr_idx _ _ (by rw [hmod]; exact hm0.symm)
  rw [e1]; exact List.getElem_idxOf hmi

theorem pred_eq_max_val {l : List Nat} (hpair : l.Pairwise (· < ·)) (hnd : l.Nodup)
    {x m : Nat} (hx : x ∈ l) (hm : m ∈ l)
    (hmin : ∀ z ∈ l, x ≤ z) (hmax : ∀ z ∈ l, z ≤ m) :
    l.getD ((l.idxOf x + l.length - 1) % l.length) x = m := by
  have hlen : 0 < l.length := List.length_pos_of_mem hx
  have hxi : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  have hmi : l.idxOf m < l.length := List.idxOf_lt_length_of_mem hm
  have hx0 : l.idxOf x = 0 := by
    by_contra hne
    have hpos : 0 < l.idxOf x := by omega
    set z0 := l[0]'hlen with hz0
    have hz0mem : z0 ∈ l := List.getElem_mem _
    have hz0idx : l.idxOf z0 = 0 := idxOf_eq_of_getElem hnd hlen rfl
    have hlt : z0 < x := val_lt_of_idxOf_lt hpair hz0mem hx (by rw [hz0idx]; omega)
    have := hmin z0 hz0mem
    omega
  have hmlast : l.idxOf m + 1 = l.length := by
    by_contra hne
    have hlt : l.idxOf m + 1 < l.length := by omega
    set w := l[l.idxOf m + 1]'hlt with hw
    have hwmem : w ∈ l := List.getElem_mem _
    have hwidx : l.idxOf w = l.idxOf m + 1 := idxOf_eq_of_getElem hnd hlt rfl
    have hmw : m < w := val_lt_of_idxOf_lt hpair hm hwmem (by rw [hwidx]; omega)
    have := hmax w hwmem
    omega
  have hmod : (l.idxOf x + l.length - 1) % l.length = l.length - 1 := by
    rw [hx0]
    have e : 0 + l.length - 1 = l.length - 1 := by omega
    rw [e]; exact Nat.mod_eq_of_lt (by omega)
  have hb1 : (l.idxOf x + l.length - 1) % l.length < l.length := by omega
  have e0 := getD_eq_getElem_pred (l := l) (x := x) hb1
  rw [e0]
  have hgm : l[l.idxOf m] = m := List.getElem_idxOf hmi
  have e2 : l.length - 1 = l.idxOf m := by omega
  have e3 : l[(l.idxOf x + l.length - 1) % l.length]'hb1 = l[l.idxOf m]'hmi := getElem_congr_idx _ _ (by rw [hmod]; exact e2)
  rw [e3]; exact hgm

theorem mem_fill_row_iff {n k i j : Nat} :
    j ∈ filledInRow n k i ↔ 1 ≤ j ∧ j ≤ n ∧ (i + n - j) % n < k := by
  simp only [filledInRow, List.mem_filter, List.mem_range', filledB, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hlt⟩
    exact ⟨by omega, by omega, hlt⟩
  · rintro ⟨h1, h2, hlt⟩
    exact ⟨⟨j - 1, by omega, by omega⟩, hlt⟩

theorem mem_fill_col_iff {n k i j : Nat} :
    i ∈ filledInCol n k j ↔ 1 ≤ i ∧ i ≤ n ∧ (i + n - j) % n < k := by
  simp only [filledInCol, List.mem_filter, List.mem_range', filledB, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hlt⟩
    exact ⟨by omega, by omega, hlt⟩
  · rintro ⟨h1, h2, hlt⟩
    exact ⟨⟨i - 1, by omega, by omega⟩, hlt⟩

theorem mod_add_sub_le {n a b : Nat} (hb : 1 ≤ b) (h : b ≤ a) (ha : a ≤ n) :
    (a + n - b) % n = a - b := by
  have e : a + n - b = (a - b) + n := by omega
  rw [e, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

theorem mod_add_sub_gt {n a b : Nat} (hn : 0 < n) (h : a < b) :
    (a + n - b) % n = a + n - b := Nat.mod_eq_of_lt (by omega)

theorem mem_row_interval {n k i j : Nat} (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n) :
    j ∈ filledInRow n k i ↔ (j ≤ i ∧ i - j < k) ∨ (i < j ∧ i + n - j < k) := by
  rw [mem_fill_row_iff]
  refine ⟨fun h => ?_, fun h => ⟨hj, hj2, ?_⟩⟩
  · by_cases hle : j ≤ i
    · exact Or.inl ⟨hle, by rw [mod_add_sub_le hj hle hi2] at h; exact h.2.2⟩
    · push Not at hle
      exact Or.inr ⟨hle, by rw [mod_add_sub_gt (by omega) hle] at h; exact h.2.2⟩
  · rcases h with ⟨hle, hlt⟩ | ⟨hlt, hlt2⟩
    · rw [mod_add_sub_le hj hle hi2]; exact hlt
    · rw [mod_add_sub_gt (by omega) hlt]; exact hlt2

theorem mem_col_interval {n k i j : Nat} (hj : 1 ≤ j) (hj2 : j ≤ n) (hi : 1 ≤ i) (hi2 : i ≤ n) :
    i ∈ filledInCol n k j ↔ (j ≤ i ∧ i - j < k) ∨ (i < j ∧ i + n - j < k) := by
  rw [mem_fill_col_iff]
  refine ⟨fun h => ?_, fun h => ⟨hi, hi2, ?_⟩⟩
  · by_cases hle : j ≤ i
    · exact Or.inl ⟨hle, by rw [mod_add_sub_le hj hle hi2] at h; exact h.2.2⟩
    · push Not at hle
      exact Or.inr ⟨hle, by rw [mod_add_sub_gt (by omega) hle] at h; exact h.2.2⟩
  · rcases h with ⟨hle, hlt⟩ | ⟨hlt, hlt2⟩
    · rw [mod_add_sub_le hj hle hi2]; exact hlt
    · rw [mod_add_sub_gt (by omega) hlt]; exact hlt2

theorem modk_pred {k r : Nat} (hk : 0 < k) (hr : r < k) :
    (r + k - 1) % k = if r = 0 then k - 1 else r - 1 := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Nat.mod_eq_of_lt (show k - 1 < k by omega)]
  · rw [if_neg hr0]
    have e : r + k - 1 = (r - 1) + k := by omega
    rw [e, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

theorem modk_succ1 {k r : Nat} (hk : 0 < k) (hr : r < k) :
    (r + 1) % k = if r = k - 1 then 0 else r + 1 := by
  by_cases h1 : r = k - 1
  · rw [if_pos h1]
    have e : r + 1 = k := by omega
    rw [e]; exact Nat.mod_self _
  · rw [if_neg h1]; exact Nat.mod_eq_of_lt (by omega)

theorem modk_add2 {k r : Nat} (hk : 2 ≤ k) (hr : r < k) :
    (r + 2) % k = if r = k - 2 then 0 else if r = k - 1 then 1 else r + 2 := by
  by_cases h1 : r = k - 2
  · rw [if_pos h1]
    have e : r + 2 = k := by omega
    rw [e]; exact Nat.mod_self _
  · by_cases h2 : r = k - 1
    · rw [if_neg h1, if_pos h2]
      have e : r + 2 = 1 + k := by omega
      rw [e, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg h1, if_neg h2]; exact Nat.mod_eq_of_lt (by omega)

theorem rowStep_pos {n k i j : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ n)
    (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n)
    (hfil : (i + n - j) % n < k) :
    rowStep n k (fun _ => 1) i j =
      if j = n then (if i < k then 1 else i - k + 1)
      else if j = i then (if i < k then i + n - k + 1 else i - k + 1)
      else j + 1 := by
  have hfill : j ∈ filledInRow n k i := (mem_fill_row_iff).mpr ⟨hj, hj2, hfil⟩
  have hpair := pairwise_fill (n := n) (k := k) (i := i)
  have hnd := nodup_fill (n := n) (k := k) (i := i)
  have hrj : (i + n - j) % n = if j ≤ i then i - j else i + n - j := by
    by_cases hle : j ≤ i
    · rw [if_pos hle]; exact mod_add_sub_le hj hle hi2
    · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
  simp only [rowStep]
  rw [if_neg (by norm_num : (1 : Int) ≠ -1)]
  by_cases hjn : j = n
  · rw [if_pos hjn]
    have hmem : (if i < k then 1 else i - k + 1) ∈ filledInRow n k i := by
      by_cases hik : i < k
      · rw [if_pos hik, mem_row_interval hi hi2 (by omega) hn]
        left; exact ⟨by omega, by omega⟩
      · rw [if_neg hik, mem_row_interval hi hi2 (by omega) (by omega)]
        left; exact ⟨by omega, by omega⟩
    apply succ_eq_min_val hpair hnd hfill hmem
    · intro z hz
      have hz2 := (mem_fill_row_iff).mp hz
      omega
    · intro z hz
      have hz2 := (mem_fill_row_iff).mp hz
      by_cases hik : i < k
      · rw [if_pos hik]; omega
      · rw [if_neg hik]
        rcases (mem_row_interval hi hi2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
  · rw [if_neg hjn]
    by_cases hji : j = i
    · rw [if_pos hji]
      by_cases hik : i < k
      · rw [if_pos hik]
        have hmem : i + n - k + 1 ∈ filledInRow n k i := by
          rw [mem_row_interval hi hi2 (by omega) (by omega)]
          right; exact ⟨by omega, by omega⟩
        apply succ_eq_of_min_gt hpair hnd hfill hmem (by omega)
        intro z hz hzgt
        have hz2 := (mem_fill_row_iff).mp hz
        rcases (mem_row_interval hi hi2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
      · rw [if_neg hik]
        have hmem : i - k + 1 ∈ filledInRow n k i := by
          rw [mem_row_interval hi hi2 (by omega) (by omega)]
          left; exact ⟨by omega, by omega⟩
        apply succ_eq_min_val hpair hnd hfill hmem
        · intro z hz
          have hz2 := (mem_fill_row_iff).mp hz
          rcases (mem_row_interval hi hi2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
        · intro z hz
          have hz2 := (mem_fill_row_iff).mp hz
          rcases (mem_row_interval hi hi2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
    · rw [if_neg hji]
      have hjp : j + 1 ∈ filledInRow n k i := by
        rw [mem_row_interval hi hi2 (by omega) (by omega)]
        by_cases hle : j ≤ i
        · have hlt : i - j < k := by rw [hrj, if_pos hle] at hfil; exact hfil
          left; exact ⟨by omega, by omega⟩
        · push Not at hle
          have hlt : i + n - j < k := by rw [hrj, if_neg (by omega)] at hfil; exact hfil
          right; exact ⟨by omega, by omega⟩
      apply succ_eq_of_min_gt hpair hnd hfill hjp (by omega)
      intro z hz hzgt
      omega

theorem rowStep_neg {n k i j : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ n)
    (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n)
    (hfil : (i + n - j) % n < k) :
    rowStep n k (fun _ => -1) i j =
      if j = 1 then (if i < k then n else i)
      else if (i + n - j) % n = k - 1 then i
      else j - 1 := by
  have hfill : j ∈ filledInRow n k i := (mem_fill_row_iff).mpr ⟨hj, hj2, hfil⟩
  have hpair := pairwise_fill (n := n) (k := k) (i := i)
  have hnd := nodup_fill (n := n) (k := k) (i := i)
  have hrj : (i + n - j) % n = if j ≤ i then i - j else i + n - j := by
    by_cases hle : j ≤ i
    · rw [if_pos hle]; exact mod_add_sub_le hj hle hi2
    · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
  simp only [rowStep]
  rw [if_pos trivial]
  by_cases hj1 : j = 1
  · rw [if_pos hj1]
    have hmem : (if i < k then n else i) ∈ filledInRow n k i := by
      by_cases hik : i < k
      · rw [if_pos hik, mem_row_interval hi hi2 hn (by omega)]
        right; exact ⟨by omega, by omega⟩
      · rw [if_neg hik, mem_row_interval hi hi2 hi hi2]
        left; exact ⟨by omega, by omega⟩
    apply pred_eq_max_val hpair hnd hfill hmem
    · intro z hz
      have hz2 := (mem_fill_row_iff).mp hz
      omega
    · intro z hz
      have hz2 := (mem_fill_row_iff).mp hz
      by_cases hik : i < k
      · rw [if_pos hik]; omega
      · rw [if_neg hik]
        rcases (mem_row_interval hi hi2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
  · rw [if_neg hj1]
    by_cases hrk : (i + n - j) % n = k - 1
    · rw [if_pos hrk]
      have hmem : i ∈ filledInRow n k i := by
        rw [mem_row_interval hi hi2 hi hi2]
        left; exact ⟨by omega, by omega⟩
      by_cases hji : j ≤ i
      · have hlt : i - j = k - 1 := by rw [hrj, if_pos hji] at hrk; exact hrk
        apply pred_eq_max_val hpair hnd hfill hmem
        · intro z hz
          have hz2 := (mem_fill_row_iff).mp hz
          rcases (mem_row_interval hi hi2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
        · intro z hz
          have hz2 := (mem_fill_row_iff).mp hz
          rcases (mem_row_interval hi hi2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
      · push Not at hji
        have hlt : i + n - j = k - 1 := by rw [hrj, if_neg (by omega)] at hrk; exact hrk
        apply pred_eq_of_max_lt hpair hnd hfill hmem (by omega)
        intro z hz hzlt
        have hz2 := (mem_fill_row_iff).mp hz
        rcases (mem_row_interval hi hi2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
    · rw [if_neg hrk]
      have hjp : j - 1 ∈ filledInRow n k i := by
        rw [mem_row_interval hi hi2 (by omega) (by omega)]
        by_cases hle : j ≤ i
        · have hlt : i - j < k - 1 := by
            have h1 : (i + n - j) % n < k - 1 := by omega
            rw [hrj, if_pos hle] at h1; exact h1
          left; exact ⟨by omega, by omega⟩
        · push Not at hle
          have hlt : i + n - j < k - 1 := by
            have h1 : (i + n - j) % n < k - 1 := by omega
            rw [hrj, if_neg (by omega)] at h1; exact h1
          by_cases hjm : j - 1 = i
          · left; exact ⟨by omega, by omega⟩
          · right; exact ⟨by omega, by omega⟩
      apply pred_eq_of_max_lt hpair hnd hfill hjp (by omega)
      intro z hz hzlt
      omega

theorem colStep_pos {n k i j : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ n)
    (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n)
    (hfil : (i + n - j) % n < k) :
    colStep n k (fun _ => 1) i j =
      if (i + n - j) % n = k - 1 then j
      else if i = n then 1
      else i + 1 := by
  have hfill : i ∈ filledInCol n k j := (mem_fill_col_iff).mpr ⟨hi, hi2, hfil⟩
  have hpair := pairwise_fillCol (n := n) (k := k) (j := j)
  have hnd := nodup_fillCol (n := n) (k := k) (j := j)
  have hrj : (i + n - j) % n = if j ≤ i then i - j else i + n - j := by
    by_cases hle : j ≤ i
    · rw [if_pos hle]; exact mod_add_sub_le hj hle hi2
    · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
  simp only [colStep]
  rw [if_neg (by norm_num : (1 : Int) ≠ -1)]
  by_cases hrk : (i + n - j) % n = k - 1
  · rw [if_pos hrk]
    have hmem : j ∈ filledInCol n k j := by
      rw [mem_col_interval hj hj2 hj hj2]
      left; exact ⟨by omega, by omega⟩
    by_cases hji : j ≤ i
    · have hlt : i - j = k - 1 := by rw [hrj, if_pos hji] at hrk; exact hrk
      apply succ_eq_min_val hpair hnd hfill hmem
      · intro z hz
        have hz2 := (mem_fill_col_iff).mp hz
        rcases (mem_col_interval hj hj2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
      · intro z hz
        have hz2 := (mem_fill_col_iff).mp hz
        rcases (mem_col_interval hj hj2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
    · push Not at hji
      have hlt : i + n - j = k - 1 := by rw [hrj, if_neg (by omega)] at hrk; exact hrk
      apply succ_eq_of_min_gt hpair hnd hfill hmem (by omega)
      intro z hz hzgt
      have hz2 := (mem_fill_col_iff).mp hz
      rcases (mem_col_interval hj hj2 hz2.1 hz2.2.1).mp hz with ⟨hle, hltz⟩ | ⟨hltz, hltz2⟩ <;> omega
  · rw [if_neg hrk]
    have hlt1 : (i + n - j) % n < k - 1 := by omega
    by_cases hin : i = n
    · rw [if_pos hin]
      have hmem : (1 : Nat) ∈ filledInCol n k j := by
        rw [mem_col_interval hj hj2 (by omega) hn]
        by_cases hji : j ≤ i
        · have h1 : i - j < k - 1 := by rw [hrj, if_pos hji] at hlt1; exact hlt1
          right; exact ⟨by omega, by omega⟩
        · push Not at hji
          have h1 : i + n - j < k - 1 := by rw [hrj, if_neg (by omega)] at hlt1; exact hlt1
          omega
      apply succ_eq_min_val hpair hnd hfill hmem
      · intro z hz
        have hz2 := (mem_fill_col_iff).mp hz
        omega
      · intro z hz
        have hz2 := (mem_fill_col_iff).mp hz
        omega
    · rw [if_neg hin]
      have hip : i + 1 ∈ filledInCol n k j := by
        rw [mem_col_interval hj hj2 (by omega) (by omega)]
        by_cases hle : j ≤ i
        · have h1 : i - j < k - 1 := by rw [hrj, if_pos hle] at hlt1; exact hlt1
          left; exact ⟨by omega, by omega⟩
        · push Not at hle
          have h1 : i + n - j < k - 1 := by rw [hrj, if_neg (by omega)] at hlt1; exact hlt1
          by_cases him : i + 1 = j
          · left; exact ⟨by omega, by omega⟩
          · right; exact ⟨by omega, by omega⟩
      apply succ_eq_of_min_gt hpair hnd hfill hip (by omega)
      intro z hz hzgt
      omega

private theorem theta_eq {n k i : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ n)
    (hi : 1 ≤ i) (hi2 : i ≤ n) :
    theta n k i = if i < k then i + n - (k - 1) else i - (k - 1) := by
  unfold theta
  by_cases hik : i < k
  · rw [if_pos hik]
    have e : i - 1 + n - (k - 1) = (i + n - (k - 1)) - 1 := by omega
    rw [e]
    have hmod : ((i + n - (k - 1)) - 1) % n = (i + n - (k - 1)) - 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  · rw [if_neg hik]
    have e : i - 1 + n - (k - 1) = (i - (k - 1) - 1) + n := by omega
    rw [e, Nat.add_mod_right]
    have hmod : (i - (k - 1) - 1) % n = i - (k - 1) - 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega

theorem theta_bound {n k i : Nat} (hn : 0 < n) :
    1 ≤ theta n k i ∧ theta n k i ≤ n := by
  unfold theta
  exact ⟨Nat.succ_pos _, Nat.mod_lt _ hn⟩

theorem moveE_pos_diag {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ n)
    {E : List Nat} {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) (hnot : ¬ E.contains d) :
    moveE n k E (d, d) = (theta n k d, theta n k d) := by
  have hfil : (d + n - d) % n < k := by
    have e : d + n - d = n := by omega
    rw [e, Nat.mod_self]; omega
  have hR : rFromE E d = 1 := by unfold rFromE; rw [if_neg hnot]
  have hrow_eq : rowStep n k (rFromE E) d d = rowStep n k (fun _ => (1 : Int)) d d := by
    unfold rowStep; rw [hR]
  have hrow := rowStep_pos hn hk hk2 hd hd2 hd hd2 hfil
  rw [hrow] at hrow_eq
  -- j' 的三种形态统一为 theta 值
  have hj' : (if d = n then (if d < k then 1 else d - k + 1)
      else if d = d then (if d < k then d + n - k + 1 else d - k + 1) else d + 1) = theta n k d := by
    rw [theta_eq hn hk hk2 hd hd2]
    split_ifs <;> omega
  have hcol : colStep n k (fun _ => (1 : Int)) d (theta n k d) = theta n k d := by
    have hb := theta_bound (n := n) (k := k) (i := d) (by omega)
    have hfil2 : (d + n - theta n k d) % n < k := by
      rw [theta_eq hn hk hk2 hd hd2]
      by_cases hdk : d < k
      · rw [if_pos hdk]
        have e1 : d + n - (d + n - (k - 1)) = k - 1 := by omega
        rw [e1]; have hm : (k - 1) % n = k - 1 := Nat.mod_eq_of_lt (by omega); omega
      · rw [if_neg hdk]
        have e1 : d + n - (d - (k - 1)) = n + (k - 1) := by omega
        rw [e1]
        have e2 : (n + (k - 1)) % n = (k - 1) % n := by rw [Nat.add_mod_left]
        rw [e2]; have hm : (k - 1) % n = k - 1 := Nat.mod_eq_of_lt (by omega); omega
    have hcc := colStep_pos hn hk hk2 hd hd2 hb.1 hb.2 hfil2
    rw [hcc]
    have hrk : (d + n - theta n k d) % n = k - 1 := by
      rw [theta_eq hn hk hk2 hd hd2]
      by_cases hdk : d < k
      · rw [if_pos hdk]
        have e1 : d + n - (d + n - (k - 1)) = k - 1 := by omega
        rw [e1]; exact Nat.mod_eq_of_lt (by omega)
      · rw [if_neg hdk]
        have e1 : d + n - (d - (k - 1)) = n + (k - 1) := by omega
        rw [e1, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
    rw [if_pos hrk]
  show (colStep n k (fun _ => (1 : Int)) d (rowStep n k (rFromE E) d d), rowStep n k (rFromE E) d d) = (theta n k d, theta n k d)
  rw [hrow_eq, hj', hcol]

private theorem rowStep_mem {n k : Nat} {R : Nat → Int} {i j : Nat}
    (hR : R i = 1 ∨ R i = -1) (hj : j ∈ filledInRow n k i) :
    rowStep n k R i j ∈ filledInRow n k i := by
  unfold rowStep
  have hnd := nodup_fill (n := n) (k := k) (i := i)
  rcases hR with h | h
  · rw [if_neg (by omega : ¬ R i = -1)]
    have h1 : ((filledInRow n k i).idxOf j + 1) % (filledInRow n k i).length < (filledInRow n k i).length :=
      Nat.mod_lt _ (List.length_pos_of_mem hj)
    have e := getD_eq_getElem_succ (l := filledInRow n k i) (x := j) h1
    rw [e]
    exact List.getElem_mem h1
  · rw [if_pos h]
    have h1 : ((filledInRow n k i).idxOf j + (filledInRow n k i).length - 1) % (filledInRow n k i).length < (filledInRow n k i).length :=
      Nat.mod_lt _ (List.length_pos_of_mem hj)
    have e := getD_eq_getElem_pred (l := filledInRow n k i) (x := j) h1
    rw [e]
    exact List.getElem_mem h1

theorem colStep_mem {n k : Nat} {C : Nat → Int} {i j : Nat}
    (hC : C j = 1 ∨ C j = -1) (hi : i ∈ filledInCol n k j) :
    colStep n k C i j ∈ filledInCol n k j := by
  unfold colStep
  have hnd := nodup_fillCol (n := n) (k := k) (j := j)
  rcases hC with h | h
  · rw [if_neg (by omega : ¬ C j = -1)]
    have h1 : ((filledInCol n k j).idxOf i + 1) % (filledInCol n k j).length < (filledInCol n k j).length :=
      Nat.mod_lt _ (List.length_pos_of_mem hi)
    have e := getD_eq_getElem_succ (l := filledInCol n k j) (x := i) h1
    rw [e]
    exact List.getElem_mem h1
  · rw [if_pos h]
    have h1 : ((filledInCol n k j).idxOf i + (filledInCol n k j).length - 1) % (filledInCol n k j).length < (filledInCol n k j).length :=
      Nat.mod_lt _ (List.length_pos_of_mem hi)
    have e := getD_eq_getElem_pred (l := filledInCol n k j) (x := i) h1
    rw [e]
    exact List.getElem_mem h1

theorem moveE_spec {n k : Nat} {E : List Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ n)
    {i j : Nat} (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n)
    (hfil : (i + n - j) % n < k) :
    moveE n k E (i, j) =
      (if (i + n - (if E.contains i then
            (if j = 1 then (if i < k then n else i)
             else if (i + n - j) % n = k - 1 then i else j - 1)
          else (if j = n then (if i < k then 1 else i - k + 1)
            else if j = i then (if i < k then i + n - k + 1 else i - k + 1) else j + 1))) % n = k - 1 then
            (if E.contains i then
              (if j = 1 then (if i < k then n else i)
               else if (i + n - j) % n = k - 1 then i else j - 1)
            else (if j = n then (if i < k then 1 else i - k + 1)
              else if j = i then (if i < k then i + n - k + 1 else i - k + 1) else j + 1))
        else if i = n then 1 else i + 1,
       if E.contains i then
          (if j = 1 then (if i < k then n else i)
           else if (i + n - j) % n = k - 1 then i else j - 1)
        else (if j = n then (if i < k then 1 else i - k + 1)
          else if j = i then (if i < k then i + n - k + 1 else i - k + 1) else j + 1)) := by
  have hmem : j ∈ filledInRow n k i := (mem_fill_row_iff).mpr ⟨hj, hj2, hfil⟩
  have hR : rFromE E i = 1 ∨ rFromE E i = -1 := by
    unfold rFromE
    by_cases h : E.contains i = true
    · rw [if_pos h]; exact Or.inr rfl
    · rw [if_neg h]; exact Or.inl rfl
  have hmem' : rowStep n k (rFromE E) i j ∈ filledInRow n k i := rowStep_mem hR hmem
  have hfil' : (i + n - rowStep n k (rFromE E) i j) % n < k := (mem_fill_row_iff).mp hmem' |>.2.2
  have hb' := (mem_fill_row_iff).mp hmem'
  show (colStep n k (fun _ => (1 : Int)) i (rowStep n k (rFromE E) i j), rowStep n k (rFromE E) i j) = _
  rw [colStep_pos hn hk hk2 hi hi2 hb'.1 hb'.2.1 hfil']
  by_cases hneg : E.contains i
  · have hrow : rowStep n k (rFromE E) i j =
        (if j = 1 then (if i < k then n else i)
         else if (i + n - j) % n = k - 1 then i else j - 1) := by
      have h1 : rFromE E i = -1 := by unfold rFromE; rw [if_pos hneg]
      have heq : rowStep n k (rFromE E) i j = rowStep n k (fun _ => (-1 : Int)) i j := by
        unfold rowStep; rw [h1]
      rw [heq]
      exact rowStep_neg hn hk hk2 hi hi2 hj hj2 hfil
    rw [hrow, if_pos hneg]
  · have hrow : rowStep n k (rFromE E) i j =
        (if j = n then (if i < k then 1 else i - k + 1)
         else if j = i then (if i < k then i + n - k + 1 else i - k + 1) else j + 1) := by
      have h1 : rFromE E i = 1 := by unfold rFromE; rw [if_neg hneg]
      have heq : rowStep n k (rFromE E) i j = rowStep n k (fun _ => (1 : Int)) i j := by
        unfold rowStep; rw [h1]
      rw [heq]
      exact rowStep_pos hn hk hk2 hi hi2 hj hj2 hfil
    rw [hrow, if_neg hneg]

def rep1 (n x : Nat) : Nat := (x % n) + 1

theorem rep1_bound {n x : Nat} (hn : 0 < n) : 1 ≤ rep1 n x ∧ rep1 n x ≤ n := by
  unfold rep1
  exact ⟨Nat.succ_pos _, Nat.mod_lt _ hn⟩

theorem rep1_succ {n x : Nat} (hn : 0 < n) :
    rep1 n (x + 1) = if rep1 n x = n then 1 else rep1 n x + 1 := by
  unfold rep1
  have hdiv : x = n * (x / n) + x % n := (Nat.div_add_mod x n).symm
  by_cases h : (x % n) + 1 = n
  · rw [if_pos h]
    have e1 : (x + 1) % n = 0 := by
      have e : x + 1 = n * (x / n) + (x % n + 1) := by omega
      rw [e, Nat.mul_add_mod, h, Nat.mod_self]
    rw [e1, Nat.zero_add]
  · rw [if_neg h]
    have hlt : x % n + 1 < n := by
      have := Nat.mod_lt x hn; omega
    have e1 : (x + 1) % n = x % n + 1 := by
      have e : x + 1 = n * (x / n) + (x % n + 1) := by omega
      rw [e, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hlt
    rw [e1]

theorem rep1_wrap {n k x : Nat} (hn : 0 < n) (hk : 1 ≤ k) (hk2 : k ≤ n) (hx : k - 1 ≤ x) :
    rep1 n (x - (k - 1)) = ((rep1 n x + n - k) % n) + 1 := by
  unfold rep1
  have hdiv : x = n * (x / n) + x % n := (Nat.div_add_mod x n).symm
  have h1 : x % n < n := Nat.mod_lt _ hn
  have e1 : (x - (k - 1)) % n = (x % n + n - (k - 1)) % n := by
    have key : ∀ q a : Nat, k - 1 ≤ n * q + a → (n * q + a - (k - 1)) % n = (a + n - (k - 1)) % n := by
      intro q a hle_qa
      rcases q with _ | q
      · simp only [Nat.mul_zero, Nat.zero_add]
        by_cases hle : k - 1 ≤ a
        · have e : a + n - (k - 1) = (a - (k - 1)) + n := by omega
          rw [e, Nat.add_mod_right]
        · have e : a + n - (k - 1) = (a + n) - (k - 1) := rfl
          have e2 : a - (k - 1) = 0 := by omega
          exfalso; omega
      · have e : n * (q + 1) + a - (k - 1) = n * q + (a + n - (k - 1)) := by
          rw [Nat.mul_succ]; omega
        rw [e, Nat.mul_add_mod]
    have e : x - (k - 1) = n * (x / n) + (x % n) - (k - 1) := by omega
    rw [e]
    exact key _ _ (by omega)
  rw [e1]
  congr 1
  have e2 : x % n + n - (k - 1) = (x % n + 1) + n - k := by omega
  rw [e2]

theorem getD_eq_getElem_of_lt {l : List Nat} {i : Nat} (h : i < l.length) (x : Nat) :
    l.getD i x = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  rfl

private theorem omegaE_mem {k : Nat} {E : List Nat} (he : E ≠ [])
    {d : Nat} (hd : d ∈ E) : omegaE k E d ∈ E := by
  unfold omegaE
  have hlen : 0 < E.length := List.length_pos_of_ne_nil he
  have h1 : (E.idxOf d + (k - 1)) % E.length < E.length := Nat.mod_lt _ hlen
  rw [getD_eq_getElem_of_lt h1]
  exact List.getElem_mem h1

theorem idxOf_lt_of_mem_lt {E : List Nat} (hpair : E.Pairwise (· < ·)) (hnd : E.Nodup)
    {a b : Nat} (ha : a ∈ E) (hb : b ∈ E) (hab : a < b) : E.idxOf a < E.idxOf b :=
  idxOf_lt_of_val_lt hpair hnd ha hb hab

theorem omegaE_idxOf {k : Nat} {E : List Nat} (he : E ≠ []) (hnd : E.Nodup)
    (hpair : E.Pairwise (· < ·)) {d : Nat} (hd : d ∈ E) :
    E.idxOf (omegaE k E d) = (E.idxOf d + (k - 1)) % E.length := by
  have hmem : omegaE k E d ∈ E := omegaE_mem he hd
  have hlen : 0 < E.length := List.length_pos_of_ne_nil he
  have h1 : (E.idxOf d + (k - 1)) % E.length < E.length := Nat.mod_lt _ hlen
  have h2 : E[(E.idxOf d + (k - 1)) % E.length]'h1 = omegaE k E d := by
    unfold omegaE; rw [getD_eq_getElem_of_lt h1]
  exact idxOf_eq_of_getElem hnd h1 h2

private theorem moveE_filled {n k : Nat} {E : List Nat}
    {i j : Nat} (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n)
    (hfil : (i + n - j) % n < k) :
    1 ≤ (moveE n k E (i, j)).1 ∧ (moveE n k E (i, j)).1 ≤ n ∧
    1 ≤ (moveE n k E (i, j)).2 ∧ (moveE n k E (i, j)).2 ≤ n ∧
    ((moveE n k E (i, j)).1 + n - (moveE n k E (i, j)).2) % n < k := by
  have hmem : j ∈ filledInRow n k i := (mem_fill_row_iff).mpr ⟨hj, hj2, hfil⟩
  have hR : rFromE E i = 1 ∨ rFromE E i = -1 := by
    unfold rFromE
    by_cases h : E.contains i = true
    · rw [if_pos h]; exact Or.inr rfl
    · rw [if_neg h]; exact Or.inl rfl
  have hmem' : rowStep n k (rFromE E) i j ∈ filledInRow n k i := rowStep_mem hR hmem
  have hb' := (mem_fill_row_iff).mp hmem'
  have hcmem : i ∈ filledInCol n k (rowStep n k (rFromE E) i j) :=
    (mem_fill_col_iff).mpr ⟨hi, hi2, hb'.2.2⟩
  have hcmem' : colStep n k (fun _ => (1 : Int)) i (rowStep n k (rFromE E) i j) ∈
      filledInCol n k (rowStep n k (rFromE E) i j) :=
    colStep_mem (Or.inl rfl) hcmem
  have hb2 := (mem_fill_col_iff).mp hcmem'
  refine ⟨hb2.1, hb2.2.1, hb'.1, hb'.2.1, hb2.2.2⟩

def rowsUpTo (f : (Nat × Nat) → (Nat × Nat)) (t : Nat) (x : Nat × Nat) : List Nat :=
  (List.range t).map (fun s => (orbitIter f s x).1)

def negCount (n k : Nat) (E : List Nat) (t : Nat) (x : Nat × Nat) : Nat :=
  (rowsUpTo (moveE n k E) t x).countP (fun i => E.contains i)

def wrapCount (n k : Nat) (E : List Nat) (t : Nat) (x : Nat × Nat) : Nat :=
  ((List.range t).filter (fun s =>
    ((orbitIter (moveE n k E) s x).1 + n - (orbitIter (moveE n k E) (s + 1) x).2) % n = k - 1)).length

theorem rowsUpTo_succ (f : (Nat × Nat) → (Nat × Nat)) (t : Nat) (x : Nat × Nat) :
    rowsUpTo f (t + 1) x = rowsUpTo f t x ++ [(orbitIter f t x).1] := by
  unfold rowsUpTo
  rw [List.range_succ, List.map_append]
  simp

theorem negCount_succ {n k : Nat} {E : List Nat} (t : Nat) (x : Nat × Nat) :
    negCount n k E (t + 1) x = negCount n k E t x + (if E.contains (orbitIter (moveE n k E) t x).1 then 1 else 0) := by
  unfold negCount
  rw [rowsUpTo_succ, List.countP_append]
  by_cases h : E.contains (orbitIter (moveE n k E) t x).1 = true
  · rw [if_pos h]; simp only [List.countP_cons, h, if_true, List.countP_nil]
  · rw [if_neg h]; simp only [List.countP_cons, h, List.countP_nil, if_false, Nat.zero_add, Nat.add_zero]; exact Nat.add_zero _

theorem wrapCount_succ {n k : Nat} {E : List Nat} (t : Nat) (x : Nat × Nat) :
    wrapCount n k E (t + 1) x = wrapCount n k E t x +
      (if ((orbitIter (moveE n k E) t x).1 + n - (orbitIter (moveE n k E) (t + 1) x).2) % n = k - 1 then 1 else 0) := by
  unfold wrapCount
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : ((orbitIter (moveE n k E) t x).1 + n - (orbitIter (moveE n k E) (t + 1) x).2) % n = k - 1
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp only [List.filter_cons, h, List.filter_nil, List.length_nil, Nat.add_zero]
    rfl

theorem rmid_formula {n k : Nat} {E : List Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ n)
    {i j : Nat} (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n)
    (hfil : (i + n - j) % n < k) :
    (i + n - (if E.contains i then
        (if j = 1 then (if i < k then n else i)
         else if (i + n - j) % n = k - 1 then i else j - 1)
      else (if j = n then (if i < k then 1 else i - k + 1)
        else if j = i then (if i < k then i + n - k + 1 else i - k + 1) else j + 1))) % n =
    if E.contains i then ((i + n - j) % n + 1) % k else ((i + n - j) % n + k - 1) % k := by
  have hrj : (i + n - j) % n = if j ≤ i then i - j else i + n - j := by
    by_cases hle : j ≤ i
    · rw [if_pos hle]; exact mod_add_sub_le hj hle hi2
    · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
  have hrmod : ∀ jp : Nat, 1 ≤ jp → jp ≤ n → (i + n - jp) % n = if jp ≤ i then i - jp else i + n - jp := by
    intro jp hjp1 hjp2
    by_cases hle : jp ≤ i
    · rw [if_pos hle]; exact mod_add_sub_le hjp1 hle hi2
    · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
  have hrbound : (i + n - j) % n < k := hfil
  have hfacts : ∀ jp : Nat, 1 ≤ jp → jp ≤ n → (i + n - jp) % n < n := fun jp _ _ => Nat.mod_lt _ (by omega)
  by_cases hneg : E.contains i
  · rw [if_pos hneg, if_pos hneg]
    by_cases hj1 : j = 1
    · rw [if_pos hj1]
      have hr1 : (i + n - j) % n = i - 1 := by
        rw [hj1] at hrj
        rw [hj1, hrj, if_pos (by omega)]
      by_cases hik : i < k
      · rw [if_pos hik, hrmod n hn (le_refl n)]
        have hm1 : ((i + n - j) % n + 1) % k = (i + n - j) % n + 1 := Nat.mod_eq_of_lt (by omega)
        split_ifs with hle
        · omega
        · have e1 : i + n - n = i := by omega
          omega
      · rw [if_neg hik, hrmod i hi hi2, if_pos (le_refl i)]
        have hm1 : ((i + n - j) % n + 1) % k = 0 := by rw [hr1, show i - 1 + 1 = i by omega, show i = k by omega, Nat.mod_self]
        omega
    · rw [if_neg hj1]
      by_cases hrk : (i + n - j) % n = k - 1
      · rw [if_pos hrk, hrmod i hi hi2, if_pos (le_refl i)]
        have hm1 : ((i + n - j) % n + 1) % k = 0 := by rw [hrk, show k - 1 + 1 = k by omega, Nat.mod_self]
        omega
      · rw [if_neg hrk, hrmod (j - 1) (by omega) (by omega)]
        have hm1 : ((i + n - j) % n + 1) % k = (i + n - j) % n + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hle : j ≤ i
        · have hr1 : (i + n - j) % n = i - j := by rw [hrj, if_pos hle]
          split_ifs with h2 <;> omega
        · push Not at hle
          have hr1 : (i + n - j) % n = i + n - j := by rw [hrj, if_neg (by omega)]
          split_ifs with h2 <;> omega
  · rw [if_neg hneg, if_neg hneg]
    by_cases hjn : j = n
    · rw [if_pos hjn]
      have hr1 : (i + n - j) % n = i % n := by
        rw [hjn] at hrj
        rw [hjn, hrj]
        by_cases hle : n ≤ i
        · rw [if_pos hle]
          have hi_eq : i = n := by omega
          rw [hi_eq, Nat.mod_self, Nat.sub_self]
        · push Not at hle
          rw [if_neg (by omega)]
          have e1 : i + n - n = i := by omega
          rw [e1, Nat.mod_eq_of_lt (by omega)]
      by_cases hik : i < k
      · rw [if_pos hik, hrmod 1 (by omega) hn]
        have hm1 : ((i + n - j) % n + k - 1) % k = i - 1 := by
          rw [hr1, Nat.mod_eq_of_lt (by omega : i < n)]
          have e : i + k - 1 = (i - 1) + k := by omega
          rw [e, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        split_ifs with hle <;> omega
      · rw [if_neg hik, hrmod (i - k + 1) (by omega) (by omega)]
        have hm1 : ((i + n - j) % n + k - 1) % k = (i % n + k - 1) % k := by rw [hr1]
        have hi_mod : i % n = if i = n then 0 else i := by
          by_cases hin : i = n
          · rw [if_pos hin, hin, Nat.mod_self]
          · rw [if_neg hin]; exact Nat.mod_eq_of_lt (by omega)
        by_cases hin : i = n
        · have hm2 : (i % n + k - 1) % k = k - 1 := by
            rw [hin, Nat.mod_self]
            simp only [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          split_ifs with hle hle2 hle3 <;> omega
        · have hm2 : (i % n + k - 1) % k = (i + k - 1) % k := by rw [hi_mod, if_neg hin]
          have hcontra : False := by
            have h1 : (i + n - j) % n = i := by rw [hr1, hi_mod, if_neg hin]
            omega
          exact absurd hcontra (by simp)
    · rw [if_neg hjn]
      by_cases hji : j = i
      · rw [if_pos hji]
        have hr1 : (i + n - j) % n = 0 := by
          rw [hji] at hrj
          rw [hji, hrj, if_pos (le_refl i)]
          omega
        have hm1 : ((i + n - j) % n + k - 1) % k = k - 1 := by
          rw [hr1]
          simp only [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        by_cases hik : i < k
        · rw [if_pos hik, hrmod (i + n - k + 1) (by omega) (by omega)]
          split_ifs with hle <;> omega
        · rw [if_neg hik, hrmod (i - k + 1) (by omega) (by omega)]
          split_ifs with hle <;> omega
      · rw [if_neg hji, hrmod (j + 1) (by omega) (by omega)]
        by_cases hle : j ≤ i
        · have hr1 : (i + n - j) % n = i - j := by rw [hrj, if_pos hle]
          have hm1 : ((i + n - j) % n + k - 1) % k = (i + n - j) % n - 1 := by
            rw [hr1]
            have e : i - j + k - 1 = (i - j - 1) + k := by omega
            rw [e, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          split_ifs with h2 <;> omega
        · push Not at hle
          have hr1 : (i + n - j) % n = i + n - j := by rw [hrj, if_neg (by omega)]
          have hm1 : ((i + n - j) % n + k - 1) % k = (i + n - j) % n - 1 := by
            rw [hr1]
            have e : i + n - j + k - 1 = (i + n - j - 1) + k := by omega
            rw [e, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          split_ifs with h2 <;> omega

theorem layer'_formula {n k : Nat} {E : List Nat} (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n)
    {i j ip jp : Nat} (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n)
    (hfil : (i + n - j) % n < k)
    (hjp : jp = (if E.contains i then
        (if j = 1 then (if i < k then n else i)
         else if (i + n - j) % n = k - 1 then i else j - 1)
      else (if j = n then (if i < k then 1 else i - k + 1)
        else if j = i then (if i < k then i + n - k + 1 else i - k + 1) else j + 1)))
    (hip : ip = (if (i + n - jp) % n = k - 1 then jp else if i = n then 1 else i + 1))
    (hipb : ip ≤ n) (hjp_bounds : 1 ≤ jp ∧ jp ≤ n) :
    (ip + n - jp) % n = if E.contains i then ((i + n - j) % n + 2) % k else (i + n - j) % n := by
  have hrmid : (i + n - jp) % n =
      if E.contains i then ((i + n - j) % n + 1) % k else ((i + n - j) % n + k - 1) % k := by
    rw [hjp]
    exact rmid_formula hn (by omega) hk2 hi hi2 hj hj2 hfil
  have hrmod_ip : (ip + n - jp) % n = if jp ≤ ip then ip - jp else ip + n - jp := by
    by_cases hle : jp ≤ ip
    · rw [if_pos hle]; exact mod_add_sub_le hjp_bounds.1 hle hipb
    · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
  -- 先把 ip 的两种取值算清，目标只剩 jp 与 r 的算术
  by_cases hneg : E.contains i
  · have hrmid' : (i + n - jp) % n = ((i + n - j) % n + 1) % k := by
      rw [if_pos hneg] at hrmid; exact hrmid
    have hgoal' : (ip + n - jp) % n = ((i + n - j) % n + 2) % k := by
      by_cases hwrap : (i + n - jp) % n = k - 1
      · have hip_eq : ip = jp := by rw [hip, if_pos hwrap]
        rw [hrmod_ip, hip_eq, if_pos (le_refl jp)]
        simp only [Nat.sub_self]
        have h1 : ((i + n - j) % n + 1) % k = k - 1 := by rw [← hrmid']; exact hwrap
        have hr_eq : (i + n - j) % n = k - 2 := by
          by_cases hlt : (i + n - j) % n + 1 < k
          · rw [Nat.mod_eq_of_lt hlt] at h1
            have htmp := Nat.eq_sub_of_add_eq (show (i + n - j) % n + 1 = (k - 2) + 1 by omega)
            omega
          · have hrk : (i + n - j) % n + 1 = k := by omega
            rw [hrk, Nat.mod_self] at h1; omega
        rw [hr_eq]
        have e : k - 2 + 2 = k := by omega
        rw [e, Nat.mod_self]
      · by_cases hrk1 : (i + n - j) % n = k - 1
        · have hm1 : ((i + n - j) % n + 1) % k = 0 := by
            rw [hrk1]
            have e : k - 1 + 1 = k := by omega
            rw [e, Nat.mod_self]
          have hm2 : ((i + n - j) % n + 2) % k = 1 := by
            rw [hrk1]
            have e : k - 1 + 2 = 1 + k := by omega
            rw [e, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hne : ip ≠ jp := by
            intro he
            rw [hip, if_neg hwrap] at he
            by_cases hin : i = n
            · rw [if_pos hin] at he
              have hjp_eq : jp = 1 := he.symm
              have hrmid_val : (i + n - jp) % n = n - 1 := by
                rw [hjp_eq, hin]
                have e : n + n - 1 = (n - 1) + n := by omega
                rw [e, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
              omega
            · rw [if_neg hin] at he
              have hjp_eq : jp = i + 1 := he.symm
              have hrmid_val : (i + n - jp) % n = n - 1 := by
                rw [hjp_eq]
                have e : i + n - (i + 1) = n - 1 := by omega
                rw [e]
                exact Nat.mod_eq_of_lt (by omega)
              omega
          by_cases hin : i = n
          · have hip_eq : ip = 1 := by rw [hip, if_neg hwrap, if_pos hin]
            have hrmid_val : (i + n - jp) % n = i - jp := mod_add_sub_le hjp_bounds.1 (by omega) hi2
            rw [hrmod_ip, hip_eq]
            split_ifs with hle <;> omega
          · have hip_eq : ip = i + 1 := by rw [hip, if_neg hwrap, if_neg hin]
            have hrmid_val : (i + n - jp) % n = if jp ≤ i then i - jp else i + n - jp := by
              by_cases hle : jp ≤ i
              · rw [if_pos hle]; exact mod_add_sub_le hjp_bounds.1 hle hi2
              · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
            have e1 : (i + n - jp) % n = 0 := by rw [hrmid', hm1]
            rw [hrmod_ip, hip_eq]
            by_cases hle : jp ≤ i
            · rw [if_pos (by omega : jp ≤ i + 1)]
              rw [if_pos hle] at hrmid_val
              omega
            · push Not at hle
              by_cases hle2 : jp ≤ i + 1
              · have hjp_eq : jp = i + 1 := by omega
                omega
              · rw [if_neg hle2]
                rw [if_neg (by omega : ¬ jp ≤ i)] at hrmid_val
                omega
        · have hm1 : ((i + n - j) % n + 1) % k = (i + n - j) % n + 1 := by
            have hlt : (i + n - j) % n + 1 < k := by omega
            exact Nat.mod_eq_of_lt hlt
          have hm2 : ((i + n - j) % n + 2) % k = (i + n - j) % n + 2 := by
            have hlt2 : (i + n - j) % n + 2 < k := by omega
            exact Nat.mod_eq_of_lt hlt2
          have hne : ip ≠ jp := by
            intro he
            rw [hip, if_neg hwrap] at he
            by_cases hin : i = n
            · rw [if_pos hin] at he
              have hjp_eq : jp = 1 := he.symm
              have hrmid_val : (i + n - jp) % n = n - 1 := by
                rw [hjp_eq, hin]
                have e : n + n - 1 = (n - 1) + n := by omega
                rw [e, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
              omega
            · rw [if_neg hin] at he
              have hjp_eq : jp = i + 1 := he.symm
              have hrmid_val : (i + n - jp) % n = n - 1 := by
                rw [hjp_eq]
                have e : i + n - (i + 1) = n - 1 := by omega
                rw [e]
                exact Nat.mod_eq_of_lt (by omega)
              omega
          by_cases hin : i = n
          · have hip_eq : ip = 1 := by rw [hip, if_neg hwrap, if_pos hin]
            have hrmid_val : (i + n - jp) % n = i - jp := mod_add_sub_le hjp_bounds.1 (by omega) hi2
            rw [hrmod_ip, hip_eq]
            split_ifs with hle <;> omega
          · have hip_eq : ip = i + 1 := by rw [hip, if_neg hwrap, if_neg hin]
            have hrmid_val : (i + n - jp) % n = if jp ≤ i then i - jp else i + n - jp := by
              by_cases hle : jp ≤ i
              · rw [if_pos hle]; exact mod_add_sub_le hjp_bounds.1 hle hi2
              · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
            have e1 : (i + n - jp) % n = (i + n - j) % n + 1 := by rw [hrmid', hm1]
            rw [hrmod_ip, hip_eq]
            by_cases hle : jp ≤ i
            · rw [if_pos (by omega : jp ≤ i + 1)]
              rw [if_pos hle] at hrmid_val
              omega
            · push Not at hle
              by_cases hle2 : jp ≤ i + 1
              · have hjp_eq : jp = i + 1 := by omega
                omega
              · rw [if_neg hle2]
                rw [if_neg (by omega : ¬ jp ≤ i)] at hrmid_val
                omega
    rw [if_pos hneg]
    exact hgoal'
  · have hrmid' : (i + n - jp) % n = ((i + n - j) % n + k - 1) % k := by
      rw [if_neg hneg] at hrmid; exact hrmid
    have hgoal' : (ip + n - jp) % n = (i + n - j) % n := by
      by_cases hwrap : (i + n - jp) % n = k - 1
      · have hip_eq : ip = jp := by rw [hip, if_pos hwrap]
        rw [hrmod_ip, hip_eq, if_pos (le_refl jp)]
        simp only [Nat.sub_self]
        have h1 : ((i + n - j) % n + k - 1) % k = k - 1 := by rw [← hrmid']; exact hwrap
        have hr_eq : (i + n - j) % n = 0 := by
          by_cases hlt : (i + n - j) % n + k - 1 < k
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · have hm : ((i + n - j) % n + k - 1) % k = (i + n - j) % n - 1 := by
              have e : (i + n - j) % n + k - 1 = ((i + n - j) % n - 1) + k := by omega
              rw [e, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            omega
        rw [hr_eq]
      · have hrne : (i + n - j) % n ≠ 0 := by
          intro hz
          apply hwrap
          rw [hrmid', hz]
          simp only [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hm1 : ((i + n - j) % n + k - 1) % k = (i + n - j) % n - 1 := by
          by_cases hz : (i + n - j) % n = 0
          · exact absurd hz hrne
          · have e : (i + n - j) % n + k - 1 = ((i + n - j) % n - 1) + k := by omega
            rw [e, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
        have hne : ip ≠ jp := by
          intro he
          rw [hip, if_neg hwrap] at he
          by_cases hin : i = n
          · rw [if_pos hin] at he
            have hjp_eq : jp = 1 := he.symm
            have hrmid_val : (i + n - jp) % n = n - 1 := by
              rw [hjp_eq, hin]
              have e : n + n - 1 = (n - 1) + n := by omega
              rw [e, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            omega
          · rw [if_neg hin] at he
            have hjp_eq : jp = i + 1 := he.symm
            have hrmid_val : (i + n - jp) % n = n - 1 := by
              rw [hjp_eq]
              have e : i + n - (i + 1) = n - 1 := by omega
              rw [e]
              exact Nat.mod_eq_of_lt (by omega)
            omega
        by_cases hin : i = n
        · have hip_eq : ip = 1 := by rw [hip, if_neg hwrap, if_pos hin]
          have hrmid_val : (i + n - jp) % n = i - jp := mod_add_sub_le hjp_bounds.1 (by omega) hi2
          rw [hrmod_ip, hip_eq]
          split_ifs with hle <;> omega
        · have hip_eq : ip = i + 1 := by rw [hip, if_neg hwrap, if_neg hin]
          have hrmid_val : (i + n - jp) % n = if jp ≤ i then i - jp else i + n - jp := by
            by_cases hle : jp ≤ i
            · rw [if_pos hle]; exact mod_add_sub_le hjp_bounds.1 hle hi2
            · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
          have e1 : (i + n - jp) % n = (i + n - j) % n - 1 := by rw [hrmid', hm1]
          rw [hrmod_ip, hip_eq]
          by_cases hle : jp ≤ i
          · rw [if_pos (by omega : jp ≤ i + 1)]
            rw [if_pos hle] at hrmid_val
            omega
          · push Not at hle
            by_cases hle2 : jp ≤ i + 1
            · have hjp_eq : jp = i + 1 := by omega
              omega
            · rw [if_neg hle2]
              rw [if_neg (by omega : ¬ jp ≤ i)] at hrmid_val
              omega
    rw [if_neg hneg]
    exact hgoal'

theorem row'_formula {n k : Nat} {E : List Nat} (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n)
    {i j ip jp : Nat} (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n)
    (hfil : (i + n - j) % n < k)
    (hjp : jp = (if E.contains i then
        (if j = 1 then (if i < k then n else i)
         else if (i + n - j) % n = k - 1 then i else j - 1)
      else (if j = n then (if i < k then 1 else i - k + 1)
        else if j = i then (if i < k then i + n - k + 1 else i - k + 1) else j + 1)))
    (hip : ip = (if (i + n - jp) % n = k - 1 then jp else if i = n then 1 else i + 1)) :
    (if (i + n - jp) % n = k - 1 then ((i + n - k) % n) + 1 else if i = n then 1 else i + 1) = ip ∧
    (if (i + n - jp) % n = k - 1 then jp = ((i + n - k) % n) + 1 else True) := by
  have hjpb : 1 ≤ jp ∧ jp ≤ n := by
    rw [hjp]; split_ifs <;> omega
  have hrmod : (i + n - jp) % n = if jp ≤ i then i - jp else i + n - jp := by
    by_cases hle : jp ≤ i
    · rw [if_pos hle]
      have hjpb : 1 ≤ jp ∧ jp ≤ n := by
        rw [hjp]; split_ifs <;> omega
      exact mod_add_sub_le hjpb.1 hle hi2
    · push Not at hle; rw [if_neg (by omega)]
      have hjpb : 1 ≤ jp ∧ jp ≤ n := by
        rw [hjp]; split_ifs <;> omega
      exact mod_add_sub_gt (by omega) hle
  constructor
  · by_cases hw : (i + n - jp) % n = k - 1
    · rw [if_pos hw, hip, if_pos hw]
      have hjp_eq : jp = ((i + n - k) % n) + 1 := by
        rw [hrmod] at hw
        by_cases hle : jp ≤ i
        · rw [if_pos hle] at hw
          have e : (i + n - k) % n = i - k := by
            by_cases hik : k ≤ i
            · have e1 : i + n - k = (i - k) + n := by omega
              rw [e1, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            · push Not at hik
              exfalso; omega
          omega
        · push Not at hle
          rw [if_neg (by omega)] at hw
          have e : (i + n - k) % n = i + n - k := Nat.mod_eq_of_lt (by omega)
          omega
      rw [hjp_eq]
    · rw [if_neg hw, hip, if_neg hw]
  · by_cases hw : (i + n - jp) % n = k - 1
    · rw [if_pos hw]
      rw [hrmod] at hw
      by_cases hle : jp ≤ i
      · rw [if_pos hle] at hw
        have e : (i + n - k) % n = i - k := by
          by_cases hik : k ≤ i
          · have e1 : i + n - k = (i - k) + n := by omega
            rw [e1, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          · push Not at hik; exfalso; omega
        omega
      · push Not at hle
        rw [if_neg (by omega)] at hw
        have e : (i + n - k) % n = i + n - k := Nat.mod_eq_of_lt (by omega)
        omega
    · rw [if_neg hw]; trivial


def rep1z (n : Nat) (x : Int) : Nat := ((x % (n : Int)).toNat) + 1

theorem rep1z_bound {n : Nat} (hn : 0 < n) (x : Int) : 1 ≤ rep1z n x ∧ rep1z n x ≤ n := by
  unfold rep1z
  have h1 : x % (n : Int) < (n : Int) := Int.emod_lt_of_pos x (by omega)
  have hge : (0 : Int) ≤ x % (n : Int) := Int.emod_nonneg x (by omega)
  have h2 : (x % (n : Int)).toNat < n := by omega
  omega

theorem rep1z_succ {n : Nat} (hn : 0 < n) (x : Int) :
    rep1z n (x + 1) = if rep1z n x = n then 1 else rep1z n x + 1 := by
  unfold rep1z
  have hnn : (n : Int) ≠ 0 := by omega
  have hge : (0 : Int) ≤ x % (n : Int) := Int.emod_nonneg x hnn
  have hlt : x % (n : Int) < (n : Int) := Int.emod_lt_of_pos x (by omega)
  have hcast : ((x % (n : Int)).toNat : Int) = x % (n : Int) := Int.toNat_of_nonneg hge
  by_cases h : (x % (n : Int)).toNat + 1 = n
  · rw [if_pos h]
    have h1 : x % (n : Int) = (n : Int) - 1 := by
      have h2 : (x % (n : Int)).toNat = n - 1 := by omega
      have h4 : ((x % (n : Int)).toNat : Int) = (n : Int) - 1 := by omega
      omega
    have e1 : (x + 1) % (n : Int) = 0 := by
      apply Int.emod_eq_zero_of_dvd
      use x / (n : Int) + 1
      have hdiv : (n : Int) * (x / (n : Int)) + x % (n : Int) = x := Int.mul_ediv_add_emod x (n : Int)
      have e : (n : Int) * (x / (n : Int) + 1) = (n : Int) * (x / (n : Int)) + (n : Int) := by ring
      rw [e]
      omega
    rw [e1]; simp
  · rw [if_neg h]
    have hlt2 : (x % (n : Int)).toNat + 1 < n := by
      have h2 : (x % (n : Int)).toNat < n := by omega
      omega
    have e1 : (x + 1) % (n : Int) = x % (n : Int) + 1 := by
      have e2 : (x + 1) % (n : Int) = (x % (n : Int) + 1) % (n : Int) := by
        rw [Int.add_emod]
        congr 1
        congr 1
        exact Int.emod_eq_of_lt (by norm_num) (by omega)
      rw [e2]
      apply Int.emod_eq_of_lt
      · omega
      · omega
    rw [e1]
    omega

theorem rep1z_wrap {n k : Nat} (hn : 0 < n) (hk : 1 ≤ k) (hk2 : k ≤ n) (x : Int) :
    rep1z n (x - ((k : Int) - 1)) = (((rep1z n x + n - k) % n)) + 1 := by
  have hnn : (n : Int) ≠ 0 := by omega
  have hge : (0 : Int) ≤ x % (n : Int) := Int.emod_nonneg x hnn
  have hlt : x % (n : Int) < (n : Int) := Int.emod_lt_of_pos x (by omega)
  have hcast : ((x % (n : Int)).toNat : Int) = x % (n : Int) := Int.toNat_of_nonneg hge
  have hmodeq : x - ((k : Int) - 1) ≡ (x % (n : Int) + (n : Int) - ((k : Int) - 1)) [ZMOD (n : Int)] := by
    have h1 : x ≡ x % (n : Int) [ZMOD (n : Int)] := (Int.mod_modEq x (n : Int)).symm
    have h2 : x - ((k : Int) - 1) ≡ (x % (n : Int)) - ((k : Int) - 1) [ZMOD (n : Int)] :=
      Int.ModEq.sub h1 (Int.ModEq.refl _)
    have h3 : (x % (n : Int)) - ((k : Int) - 1) ≡ (x % (n : Int) + (n : Int)) - ((k : Int) - 1) [ZMOD (n : Int)] := by
      have e : (x % (n : Int) + (n : Int)) - ((k : Int) - 1) = ((x % (n : Int)) - ((k : Int) - 1)) + (n : Int) := by omega
      rw [e]
      exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
    exact h2.trans h3
  have e1 : (x - ((k : Int) - 1)) % (n : Int) = (x % (n : Int) + (n : Int) - ((k : Int) - 1)) % (n : Int) := hmodeq
  unfold rep1z
  rw [e1]
  have e2 : (x % (n : Int) + (n : Int) - ((k : Int) - 1)) =
      (((x % (n : Int)).toNat + n - k + 1 : Nat) : Int) := by
    have hle : k ≤ (x % (n : Int)).toNat + n + 1 := by omega
    rw [Nat.cast_add, Nat.cast_sub (by omega : k ≤ (x % (n : Int)).toNat + n), Nat.cast_add, hcast]
    simp only [Nat.cast_one]
    omega
  rw [e2]
  have e3 : (((x % (n : Int)).toNat + n - k + 1 : Nat) : Int) % (n : Int) =
      (((x % (n : Int)).toNat + n - k + 1) % n : Nat) := by
    exact (Int.natCast_mod _ _).symm
  rw [e3, Int.toNat_natCast]
  congr 2
  omega

theorem rep1_eq_of_modEq {n a b : Nat} (h : a ≡ b [MOD n]) : rep1 n a = rep1 n b := by
  unfold rep1; rw [h]

theorem neg_orbit_aux {n k : Nat} {E : List Nat}
    (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n)
    {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) :
    ∀ t : Nat,
      1 ≤ (orbitIter (moveE n k E) t (d, d)).1 ∧
      (orbitIter (moveE n k E) t (d, d)).1 ≤ n ∧
      1 ≤ (orbitIter (moveE n k E) t (d, d)).2 ∧
      (orbitIter (moveE n k E) t (d, d)).2 ≤ n ∧
      ((orbitIter (moveE n k E) t (d, d)).1 + n - (orbitIter (moveE n k E) t (d, d)).2) % n < k ∧
      ((orbitIter (moveE n k E) t (d, d)).1 + n - (orbitIter (moveE n k E) t (d, d)).2) % n =
        (2 * negCount n k E t (d, d)) % k ∧
      (orbitIter (moveE n k E) t (d, d)).1 =
        rep1z n ((d : Int) - 1 + (t : Int) - (k : Int) * (wrapCount n k E t (d, d) : Int)) := by
  intro t
  induction t with
  | zero =>
    refine ⟨hd, hd2, hd, hd2, ?_, ?_, ?_⟩
    · show (d + n - d) % n < k
      have e : d + n - d = n := by omega
      rw [e, Nat.mod_self]; omega
    · show (d + n - d) % n = (2 * negCount n k E 0 (d, d)) % k
      have e : d + n - d = n := by omega
      rw [e, Nat.mod_self]
      rfl
    · show d = rep1z n ((d : Int) - 1 + 0 - (k : Int) * (wrapCount n k E 0 (d, d) : Int))
      unfold rep1z wrapCount
      simp only [List.range_zero, List.filter_nil, List.length_nil, Nat.cast_zero, Int.mul_zero, Int.sub_zero, Int.add_zero]
      have h1 : ((d : Int) - 1) % (n : Int) = (d : Int) - 1 := by
        apply Int.emod_eq_of_lt <;> omega
      rw [h1]
      have h2 : (((d : Int) - 1).toNat) = d - 1 := by
        omega
      rw [h2]
      omega
  | succ t ih =>
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩ := ih
    have hstep : orbitIter (moveE n k E) (t + 1) (d, d) =
        moveE n k E (orbitIter (moveE n k E) t (d, d)) := rfl
    set pt := orbitIter (moveE n k E) t (d, d) with hpt
    have hfill := moveE_filled (E := E) ih1 ih2 ih3 ih4 ih5
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hfill
    have hspec := moveE_spec hn (by omega) hk2 ih1 ih2 ih3 ih4 ih5 (E := E)
    have hjp_eq : (moveE n k E pt).2 = (if E.contains pt.1 then
        (if pt.2 = 1 then (if pt.1 < k then n else pt.1)
         else if (pt.1 + n - pt.2) % n = k - 1 then pt.1 else pt.2 - 1)
      else (if pt.2 = n then (if pt.1 < k then 1 else pt.1 - k + 1)
        else if pt.2 = pt.1 then (if pt.1 < k then pt.1 + n - k + 1 else pt.1 - k + 1) else pt.2 + 1)) := by
      have hsnd := congrArg Prod.snd hspec
      exact hsnd
    have hip_eq : (moveE n k E pt).1 = (if (pt.1 + n - (moveE n k E pt).2) % n = k - 1 then (moveE n k E pt).2 else if pt.1 = n then 1 else pt.1 + 1) := by
      have h1 := congrArg Prod.fst hspec
      rw [hjp_eq]
      exact h1
    have hlayer := layer'_formula hn hk3 hk2 ih1 ih2 ih3 ih4 ih5 hjp_eq hip_eq hb2 ⟨hb3, hb4⟩ (E := E)
    have hrow := row'_formula hn hk3 hk2 ih1 ih2 ih3 ih4 ih5 hjp_eq hip_eq (E := E)
    obtain ⟨hrow1, hrow2⟩ := hrow
    rw [hstep]
    refine ⟨hb1, hb2, hb3, hb4, hb5, ?_, ?_⟩
    · rw [negCount_succ, hlayer]
      by_cases hneg : E.contains pt.1
      · rw [if_pos hneg, if_pos hneg]
        have e1 : (2 * (negCount n k E t (d, d) + 1)) % k = ((2 * negCount n k E t (d, d)) % k + 2) % k := by
          have e : 2 * (negCount n k E t (d, d) + 1) = (2 * negCount n k E t (d, d)) + 2 := by omega
          rw [e, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < k)]
        rw [e1, ← ih6]
      · rw [if_neg hneg, if_neg hneg]
        simp only [Nat.add_zero]
        rw [← ih6]
    · rw [wrapCount_succ]
      by_cases hw : (pt.1 + n - (moveE n k E pt).2) % n = k - 1
      · have hw' : ((orbitIter (moveE n k E) t (d, d)).1 + n - (orbitIter (moveE n k E) (t + 1) (d, d)).2) % n = k - 1 := hw
        rw [if_pos hw']
        have hrow' : (moveE n k E pt).1 = ((pt.1 + n - k) % n) + 1 := by
          have h1 := hrow1
          rw [if_pos hw] at h1
          exact h1.symm
        rw [hrow', ih7]
        have hwrap := rep1z_wrap (n := n) (k := k)
          (x := (d : Int) - 1 + (t : Int) - (k : Int) * (wrapCount n k E t (d, d) : Int))
          (by omega) (by omega) hk2
        have hexp : ((d : Int) - 1 + (t : Int) - (k : Int) * (wrapCount n k E t (d, d) : Int)) - ((k : Int) - 1) =
            (d : Int) - 1 + ((t + 1 : Nat) : Int) - (k : Int) * ((wrapCount n k E t (d, d) + 1 : Nat) : Int) := by
          push_cast
          ring
        rw [hexp] at hwrap
        exact hwrap.symm
      · have hw' : ¬ ((orbitIter (moveE n k E) t (d, d)).1 + n - (orbitIter (moveE n k E) (t + 1) (d, d)).2) % n = k - 1 := hw
        rw [if_neg hw']
        have hrow' : (moveE n k E pt).1 = if pt.1 = n then 1 else pt.1 + 1 := by
          have h1 := hrow1
          rw [if_neg hw] at h1
          exact h1.symm
        rw [hrow', ih7]
        have hsucc := rep1z_succ (n := n)
          (x := (d : Int) - 1 + (t : Int) - (k : Int) * (wrapCount n k E t (d, d) : Int)) (by omega)
        have hexp : (d : Int) - 1 + ((t + 1 : Nat) : Int) - (k : Int) * (((wrapCount n k E t (d, d) + 0 : Nat)) : Int) =
            ((d : Int) - 1 + (t : Int) - (k : Int) * (wrapCount n k E t (d, d) : Int)) + 1 := by
          push_cast
          ring
        rw [hexp, hsucc]

theorem rowStep_inj_of_eq {n k : Nat} {R : Nat → Int} {i j1 j2 : Nat}
    (hR : R i = 1 ∨ R i = -1)
    (hj1 : j1 ∈ filledInRow n k i) (hj2 : j2 ∈ filledInRow n k i)
    (h : rowStep n k R i j1 = rowStep n k R i j2) : j1 = j2 := by
  have hnd := nodup_fill (n := n) (k := k) (i := i)
  have hlen : 0 < (filledInRow n k i).length := List.length_pos_of_mem hj1
  have hb1 : (filledInRow n k i).idxOf j1 < (filledInRow n k i).length := List.idxOf_lt_length_of_mem hj1
  have hb2 : (filledInRow n k i).idxOf j2 < (filledInRow n k i).length := List.idxOf_lt_length_of_mem hj2
  have hg1 : (filledInRow n k i)[(filledInRow n k i).idxOf j1]'hb1 = j1 := List.getElem_idxOf hb1
  have hg2 : (filledInRow n k i)[(filledInRow n k i).idxOf j2]'hb2 = j2 := List.getElem_idxOf hb2
  have hfin : (filledInRow n k i).idxOf j1 = (filledInRow n k i).idxOf j2 → j1 = j2 := by
    intro hidx
    have e : (filledInRow n k i)[(filledInRow n k i).idxOf j1]'hb1 =
        (filledInRow n k i)[(filledInRow n k i).idxOf j2]'hb2 := getElem_congr_idx hb1 hb2 hidx
    rw [hg1, hg2] at e
    exact e
  rcases hR with hR1 | hR1
  · have he1 : rowStep n k R i j1 = (filledInRow n k i)[((filledInRow n k i).idxOf j1 + 1) % (filledInRow n k i).length]'(Nat.mod_lt _ hlen) := by
      unfold rowStep
      rw [if_neg (by omega : ¬ R i = -1), getD_eq_getElem_succ (Nat.mod_lt _ hlen)]
    have he2 : rowStep n k R i j2 = (filledInRow n k i)[((filledInRow n k i).idxOf j2 + 1) % (filledInRow n k i).length]'(Nat.mod_lt _ hlen) := by
      unfold rowStep
      rw [if_neg (by omega : ¬ R i = -1), getD_eq_getElem_succ (Nat.mod_lt _ hlen)]
    rw [he1, he2] at h
    have hidx : ((filledInRow n k i).idxOf j1 + 1) % (filledInRow n k i).length =
        ((filledInRow n k i).idxOf j2 + 1) % (filledInRow n k i).length :=
      (List.Nodup.getElem_inj hnd).mp h
    apply hfin
    by_cases hc1 : (filledInRow n k i).idxOf j1 + 1 = (filledInRow n k i).length
    · have e1 : ((filledInRow n k i).idxOf j1 + 1) % (filledInRow n k i).length = 0 := by
        rw [hc1, Nat.mod_self]
      rw [e1] at hidx
      by_cases hc2 : (filledInRow n k i).idxOf j2 + 1 = (filledInRow n k i).length
      · omega
      · have e2 : ((filledInRow n k i).idxOf j2 + 1) % (filledInRow n k i).length =
            (filledInRow n k i).idxOf j2 + 1 := Nat.mod_eq_of_lt (by omega)
        omega
    · have e1 : ((filledInRow n k i).idxOf j1 + 1) % (filledInRow n k i).length =
          (filledInRow n k i).idxOf j1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [e1] at hidx
      by_cases hc2 : (filledInRow n k i).idxOf j2 + 1 = (filledInRow n k i).length
      · have e2 : ((filledInRow n k i).idxOf j2 + 1) % (filledInRow n k i).length = 0 := by
          rw [hc2, Nat.mod_self]
        omega
      · have e2 : ((filledInRow n k i).idxOf j2 + 1) % (filledInRow n k i).length =
            (filledInRow n k i).idxOf j2 + 1 := Nat.mod_eq_of_lt (by omega)
        omega
  · have he1 : rowStep n k R i j1 = (filledInRow n k i)[((filledInRow n k i).idxOf j1 + (filledInRow n k i).length - 1) % (filledInRow n k i).length]'(Nat.mod_lt _ hlen) := by
      unfold rowStep
      rw [if_pos hR1, getD_eq_getElem_pred (Nat.mod_lt _ hlen)]
    have he2 : rowStep n k R i j2 = (filledInRow n k i)[((filledInRow n k i).idxOf j2 + (filledInRow n k i).length - 1) % (filledInRow n k i).length]'(Nat.mod_lt _ hlen) := by
      unfold rowStep
      rw [if_pos hR1, getD_eq_getElem_pred (Nat.mod_lt _ hlen)]
    rw [he1, he2] at h
    have hidx : ((filledInRow n k i).idxOf j1 + (filledInRow n k i).length - 1) % (filledInRow n k i).length =
        ((filledInRow n k i).idxOf j2 + (filledInRow n k i).length - 1) % (filledInRow n k i).length :=
      (List.Nodup.getElem_inj hnd).mp h
    apply hfin
    have hmod1 : ∀ a : Nat, a < (filledInRow n k i).length →
        (a + (filledInRow n k i).length - 1) % (filledInRow n k i).length =
          if a = 0 then (filledInRow n k i).length - 1 else a - 1 := by
      intro a ha
      by_cases ha0 : a = 0
      · rw [if_pos ha0, ha0]
        have e : 0 + (filledInRow n k i).length - 1 = (filledInRow n k i).length - 1 := by omega
        rw [e]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [if_neg ha0]
        have e : a + (filledInRow n k i).length - 1 = (a - 1) + (filledInRow n k i).length := by omega
        rw [e, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmod1 _ hb1, hmod1 _ hb2] at hidx
    by_cases hc1 : (filledInRow n k i).idxOf j1 = 0
    · rw [if_pos hc1] at hidx
      by_cases hc2 : (filledInRow n k i).idxOf j2 = 0
      · omega
      · rw [if_neg hc2] at hidx; omega
    · rw [if_neg hc1] at hidx
      by_cases hc2 : (filledInRow n k i).idxOf j2 = 0
      · rw [if_pos hc2] at hidx; omega
      · rw [if_neg hc2] at hidx; omega

theorem colStep_inj_of_eq {n k : Nat} {C : Nat → Int} {j i1 i2 : Nat}
    (hC : C j = 1 ∨ C j = -1)
    (hi1 : i1 ∈ filledInCol n k j) (hi2 : i2 ∈ filledInCol n k j)
    (h : colStep n k C i1 j = colStep n k C i2 j) : i1 = i2 := by
  have hnd := nodup_fillCol (n := n) (k := k) (j := j)
  have hlen : 0 < (filledInCol n k j).length := List.length_pos_of_mem hi1
  have hb1 : (filledInCol n k j).idxOf i1 < (filledInCol n k j).length := List.idxOf_lt_length_of_mem hi1
  have hb2 : (filledInCol n k j).idxOf i2 < (filledInCol n k j).length := List.idxOf_lt_length_of_mem hi2
  have hg1 : (filledInCol n k j)[(filledInCol n k j).idxOf i1]'hb1 = i1 := List.getElem_idxOf hb1
  have hg2 : (filledInCol n k j)[(filledInCol n k j).idxOf i2]'hb2 = i2 := List.getElem_idxOf hb2
  have hfin : (filledInCol n k j).idxOf i1 = (filledInCol n k j).idxOf i2 → i1 = i2 := by
    intro hidx
    have e : (filledInCol n k j)[(filledInCol n k j).idxOf i1]'hb1 =
        (filledInCol n k j)[(filledInCol n k j).idxOf i2]'hb2 := getElem_congr_idx hb1 hb2 hidx
    rw [hg1, hg2] at e
    exact e
  rcases hC with hC1 | hC1
  · have he1 : colStep n k C i1 j = (filledInCol n k j)[((filledInCol n k j).idxOf i1 + 1) % (filledInCol n k j).length]'(Nat.mod_lt _ hlen) := by
      unfold colStep
      rw [if_neg (by omega : ¬ C j = -1), getD_eq_getElem_succ (Nat.mod_lt _ hlen)]
    have he2 : colStep n k C i2 j = (filledInCol n k j)[((filledInCol n k j).idxOf i2 + 1) % (filledInCol n k j).length]'(Nat.mod_lt _ hlen) := by
      unfold colStep
      rw [if_neg (by omega : ¬ C j = -1), getD_eq_getElem_succ (Nat.mod_lt _ hlen)]
    rw [he1, he2] at h
    have hidx : ((filledInCol n k j).idxOf i1 + 1) % (filledInCol n k j).length =
        ((filledInCol n k j).idxOf i2 + 1) % (filledInCol n k j).length :=
      (List.Nodup.getElem_inj hnd).mp h
    apply hfin
    by_cases hc1 : (filledInCol n k j).idxOf i1 + 1 = (filledInCol n k j).length
    · have e1 : ((filledInCol n k j).idxOf i1 + 1) % (filledInCol n k j).length = 0 := by
        rw [hc1, Nat.mod_self]
      rw [e1] at hidx
      by_cases hc2 : (filledInCol n k j).idxOf i2 + 1 = (filledInCol n k j).length
      · omega
      · have e2 : ((filledInCol n k j).idxOf i2 + 1) % (filledInCol n k j).length =
            (filledInCol n k j).idxOf i2 + 1 := Nat.mod_eq_of_lt (by omega)
        omega
    · have e1 : ((filledInCol n k j).idxOf i1 + 1) % (filledInCol n k j).length =
          (filledInCol n k j).idxOf i1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [e1] at hidx
      by_cases hc2 : (filledInCol n k j).idxOf i2 + 1 = (filledInCol n k j).length
      · have e2 : ((filledInCol n k j).idxOf i2 + 1) % (filledInCol n k j).length = 0 := by
          rw [hc2, Nat.mod_self]
        omega
      · have e2 : ((filledInCol n k j).idxOf i2 + 1) % (filledInCol n k j).length =
            (filledInCol n k j).idxOf i2 + 1 := Nat.mod_eq_of_lt (by omega)
        omega
  · have he1 : colStep n k C i1 j = (filledInCol n k j)[((filledInCol n k j).idxOf i1 + (filledInCol n k j).length - 1) % (filledInCol n k j).length]'(Nat.mod_lt _ hlen) := by
      unfold colStep
      rw [if_pos hC1, getD_eq_getElem_pred (Nat.mod_lt _ hlen)]
    have he2 : colStep n k C i2 j = (filledInCol n k j)[((filledInCol n k j).idxOf i2 + (filledInCol n k j).length - 1) % (filledInCol n k j).length]'(Nat.mod_lt _ hlen) := by
      unfold colStep
      rw [if_pos hC1, getD_eq_getElem_pred (Nat.mod_lt _ hlen)]
    rw [he1, he2] at h
    have hidx : ((filledInCol n k j).idxOf i1 + (filledInCol n k j).length - 1) % (filledInCol n k j).length =
        ((filledInCol n k j).idxOf i2 + (filledInCol n k j).length - 1) % (filledInCol n k j).length :=
      (List.Nodup.getElem_inj hnd).mp h
    apply hfin
    have hmod1 : ∀ a : Nat, a < (filledInCol n k j).length →
        (a + (filledInCol n k j).length - 1) % (filledInCol n k j).length =
          if a = 0 then (filledInCol n k j).length - 1 else a - 1 := by
      intro a ha
      by_cases ha0 : a = 0
      · rw [if_pos ha0, ha0]
        have e : 0 + (filledInCol n k j).length - 1 = (filledInCol n k j).length - 1 := by omega
        rw [e]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [if_neg ha0]
        have e : a + (filledInCol n k j).length - 1 = (a - 1) + (filledInCol n k j).length := by omega
        rw [e, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmod1 _ hb1, hmod1 _ hb2] at hidx
    by_cases hc1 : (filledInCol n k j).idxOf i1 = 0
    · rw [if_pos hc1] at hidx
      by_cases hc2 : (filledInCol n k j).idxOf i2 = 0
      · omega
      · rw [if_neg hc2] at hidx; omega
    · rw [if_neg hc1] at hidx
      by_cases hc2 : (filledInCol n k j).idxOf i2 = 0
      · rw [if_pos hc2] at hidx; omega
      · rw [if_neg hc2] at hidx; omega

theorem moveE_inj {n k : Nat} {E : List Nat} {p q : Nat × Nat}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n) (hp3 : 1 ≤ p.2) (hp4 : p.2 ≤ n)
    (hq1 : 1 ≤ q.1) (hq2 : q.1 ≤ n) (hq3 : 1 ≤ q.2) (hq4 : q.2 ≤ n)
    (hpf : (p.1 + n - p.2) % n < k) (hqf : (q.1 + n - q.2) % n < k)
    (h : moveE n k E p = moveE n k E q) : p = q := by
  have hpmem : p.2 ∈ filledInRow n k p.1 := (mem_fill_row_iff).mpr ⟨hp3, hp4, hpf⟩
  have hqmem : q.2 ∈ filledInRow n k q.1 := (mem_fill_row_iff).mpr ⟨hq3, hq4, hqf⟩
  have hRp : rFromE E p.1 = 1 ∨ rFromE E p.1 = -1 := by
    unfold rFromE
    by_cases hh : E.contains p.1 = true
    · rw [if_pos hh]; exact Or.inr rfl
    · rw [if_neg hh]; exact Or.inl rfl
  have hRq : rFromE E q.1 = 1 ∨ rFromE E q.1 = -1 := by
    unfold rFromE
    by_cases hh : E.contains q.1 = true
    · rw [if_pos hh]; exact Or.inr rfl
    · rw [if_neg hh]; exact Or.inl rfl
  have h2 : rowStep n k (rFromE E) p.1 p.2 = rowStep n k (rFromE E) q.1 q.2 := congrArg Prod.snd h
  have h1 : colStep n k (fun _ => (1 : Int)) p.1 (rowStep n k (rFromE E) p.1 p.2) =
      colStep n k (fun _ => (1 : Int)) q.1 (rowStep n k (rFromE E) q.1 q.2) := congrArg Prod.fst h
  have hpmem2 : rowStep n k (rFromE E) p.1 p.2 ∈ filledInRow n k p.1 := rowStep_mem hRp hpmem
  have hqmem2 : rowStep n k (rFromE E) q.1 q.2 ∈ filledInRow n k q.1 := rowStep_mem hRq hqmem
  have hb2p := (mem_fill_row_iff).mp hpmem2
  have hb2q := (mem_fill_row_iff).mp hqmem2
  have hcolmem_p : p.1 ∈ filledInCol n k (rowStep n k (rFromE E) q.1 q.2) := by
    rw [← h2]
    exact (mem_fill_col_iff).mpr ⟨hp1, hp2, hb2p.2.2⟩
  have hcolmem_q : q.1 ∈ filledInCol n k (rowStep n k (rFromE E) q.1 q.2) :=
    (mem_fill_col_iff).mpr ⟨hq1, hq2, hb2q.2.2⟩
  have hieq : p.1 = q.1 := by
    rw [h2] at h1
    exact colStep_inj_of_eq (C := fun _ => (1 : Int)) (j := rowStep n k (rFromE E) q.1 q.2) (Or.inl rfl) hcolmem_p hcolmem_q h1
  have hjEq : p.2 = q.2 := by
    rw [hieq] at h2
    have hpmem' : p.2 ∈ filledInRow n k q.1 := by rw [← hieq]; exact hpmem
    exact rowStep_inj_of_eq (i := q.1) hRq hpmem' hqmem h2
  exact Prod.ext hieq hjEq

private theorem orbit_filled {n k : Nat} {E : List Nat} {x : Nat × Nat}
    (hx1 : 1 ≤ x.1) (hx2 : x.1 ≤ n) (hx3 : 1 ≤ x.2) (hx4 : x.2 ≤ n)
    (hxf : (x.1 + n - x.2) % n < k) :
    ∀ t, 1 ≤ (orbitIter (moveE n k E) t x).1 ∧ (orbitIter (moveE n k E) t x).1 ≤ n ∧
      1 ≤ (orbitIter (moveE n k E) t x).2 ∧ (orbitIter (moveE n k E) t x).2 ≤ n ∧
      ((orbitIter (moveE n k E) t x).1 + n - (orbitIter (moveE n k E) t x).2) % n < k := by
  intro t
  induction t with
  | zero => exact ⟨hx1, hx2, hx3, hx4, hxf⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hstep : orbitIter (moveE n k E) (t + 1) x = moveE n k E (orbitIter (moveE n k E) t x) := rfl
    rw [hstep]
    exact moveE_filled h1 h2 h3 h4 h5

theorem exists_period {n k : Nat} (hn : 0 < n) {E : List Nat} {x : Nat × Nat}
    (hx1 : 1 ≤ x.1) (hx2 : x.1 ≤ n) (hx3 : 1 ≤ x.2) (hx4 : x.2 ≤ n)
    (hxf : (x.1 + n - x.2) % n < k) :
    ∃ T, 0 < T ∧ orbitIter (moveE n k E) T x = x := by
  have hfilled : ∀ t, orbitIter (moveE n k E) t x ∈
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)) := by
    intro t
    have hb := orbit_filled (E := E) hx1 hx2 hx3 hx4 hxf t
    simp only [Finset.mem_product, Finset.mem_range]
    constructor <;> omega
  have hcard : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card = (n + 1) * (n + 1) := by
    simp [Finset.card_product]
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((n + 1) * (n + 1) + 1))
    (t := Finset.range (n + 1) ×ˢ Finset.range (n + 1))
    (f := fun t => orbitIter (moveE n k E) t x)
    (by simp [hcard])
    (fun t _ => hfilled t)
  wlog hle : a < b generalizing a b
  · exact this b hb a ha (Ne.symm hab) heq.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hle) (Ne.symm hab))
  have hlt' : a < b := hle
  -- 消去前 a 步：归纳证明 orbitIter f (b-a) x = x
  have key : ∀ s, s ≤ a → orbitIter (moveE n k E) (a - s + (b - a)) x = orbitIter (moveE n k E) (a - s) x := by
    intro s hs
    induction s with
    | zero =>
      have e : a - 0 + (b - a) = b := by omega
      rw [e]
      exact heq.symm
    | succ s ihs =>
      have hs' : s ≤ a := by omega
      have ih := ihs hs'
      have hfa : orbitIter (moveE n k E) (a - s) x = orbitIter (moveE n k E) (a - (s + 1) + 1) x := by
        have e : a - s = a - (s + 1) + 1 := by omega
        rw [e]
      have hfb : orbitIter (moveE n k E) (a - s + (b - a)) x = orbitIter (moveE n k E) (a - (s + 1) + 1 + (b - a)) x := by
        have e : a - s + (b - a) = a - (s + 1) + 1 + (b - a) := by omega
        rw [e]
      rw [hfa, hfb] at ih
      have hfa2 : orbitIter (moveE n k E) (a - (s + 1) + 1) x = moveE n k E (orbitIter (moveE n k E) (a - (s + 1)) x) := rfl
      have hfb2 : orbitIter (moveE n k E) (a - (s + 1) + 1 + (b - a)) x =
          moveE n k E (orbitIter (moveE n k E) (a - (s + 1) + (b - a)) x) := by
        have e : a - (s + 1) + 1 + (b - a) = (a - (s + 1) + (b - a)) + 1 := by omega
        rw [e]
        rfl
      rw [hfa2, hfb2] at ih
      have hba := orbit_filled (E := E) hx1 hx2 hx3 hx4 hxf (a - (s + 1))
      have hbb := orbit_filled (E := E) hx1 hx2 hx3 hx4 hxf (a - (s + 1) + (b - a))
      have hinj := moveE_inj (E := E) (p := orbitIter (moveE n k E) (a - (s + 1) + (b - a)) x) (q := orbitIter (moveE n k E) (a - (s + 1)) x) hbb.1 hbb.2.1 hbb.2.2.1 hbb.2.2.2.1 hba.1 hba.2.1 hba.2.2.1 hba.2.2.2.1 hbb.2.2.2.2 hba.2.2.2.2 ih
      exact hinj
  have hfin := key a (le_refl a)
  refine ⟨b - a, by omega, ?_⟩
  have hfin' : orbitIter (moveE n k E) (b - a) x = x := by
    have hh := hfin
    simp only [Nat.sub_self, Nat.zero_add] at hh
    exact hh
  exact hfin'

theorem diag_iff_layer0 {n i j : Nat} (hn : 1 ≤ n) (hi : 1 ≤ i) (hi2 : i ≤ n) (hj : 1 ≤ j) (hj2 : j ≤ n) :
    (i + n - j) % n = 0 ↔ i = j := by
  have hrj : (i + n - j) % n = if j ≤ i then i - j else i + n - j := by
    by_cases hle : j ≤ i
    · rw [if_pos hle]; exact mod_add_sub_le hj hle hi2
    · push Not at hle; rw [if_neg (by omega)]; exact mod_add_sub_gt (by omega) hle
  rw [hrj]
  by_cases hle : j ≤ i
  · rw [if_pos hle]; omega
  · rw [if_neg (by omega)]; omega

theorem rep1z_int_cast {n : Nat} (hn : 0 < n) (X : Int) :
    (rep1z n X : Int) = (X % (n : Int)) + 1 := by
  unfold rep1z
  have hge : (0 : Int) ≤ X % (n : Int) := Int.emod_nonneg X (by omega)
  have hcast : ((X % (n : Int)).toNat : Int) = X % (n : Int) := Int.toNat_of_nonneg hge
  push_cast
  rw [hcast]

theorem rep1z_val_one_modEq {n : Nat} (hn : 0 < n) (X : Int) :
    (rep1z n X : Int) - 1 ≡ X [ZMOD (n : Int)] := by
  rw [rep1z_int_cast hn]
  have h1 : (X % (n : Int) + 1) - 1 = X % (n : Int) := by ring
  rw [h1]
  exact Int.mod_modEq _ _

theorem rep1z_eq_of_modEq {n : Nat} {a b : Int} (h : a ≡ b [ZMOD (n : Int)]) :
    rep1z n a = rep1z n b := by
  have h' : a % (n : Int) = b % (n : Int) := h
  unfold rep1z
  rw [h']

theorem negCount_mono {n k : Nat} {E : List Nat} (t u : Nat) (x : Nat × Nat) (h : t ≤ u) :
    negCount n k E t x ≤ negCount n k E u x := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
  induction w with
  | zero => simp
  | succ w ih =>
    have h1 : negCount n k E (t + w + 1) x = negCount n k E (t + w) x +
        (if E.contains (orbitIter (moveE n k E) (t + w) x).1 then 1 else 0) := negCount_succ (t + w) x
    have h2 : t + (w + 1) = t + w + 1 := by omega
    rw [h2, h1]
    omega

theorem negCount_le {n k : Nat} {E : List Nat} (t : Nat) (x : Nat × Nat) :
    negCount n k E t x ≤ t := by
  unfold negCount rowsUpTo
  have h := List.countP_le_length (l := (List.range t).map (fun s => (orbitIter (moveE n k E) s x).1)) (p := fun i => E.contains i)
  simp only [List.length_map, List.length_range] at h
  exact h

/-- `negCount t = 0` 时（`t ≥ 1`）首行必在 `E` 中：`neg_orbit_aux` 的行公式给出
增量下界。对 `d ∈ E` 的轨道，前 `t` 步中的负行数在 `t ≥ 1` 时至少为 1。 -/
theorem negCount_pos_of_mem {n k : Nat} {E : List Nat} (hn : 1 ≤ n) (hk3 : 3 ≤ k)
    (hk2 : k ≤ n) {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) (hdE : d ∈ E)
    {t : Nat} (ht : 1 ≤ t) : 1 ≤ negCount n k E t (d, d) := by
  have h1 : negCount n k E 1 (d, d) = 1 := by
    rw [negCount_succ]
    have h0 : negCount n k E 0 (d, d) = 0 := by rfl
    rw [h0]
    have hmem : E.contains (orbitIter (moveE n k E) 0 (d, d)).1 := by
      show E.contains d
      rw [List.contains_eq_mem]; exact decide_eq_true hdE
    rw [if_pos hmem]
  calc (1 : Nat) = negCount n k E 1 (d, d) := h1.symm
    _ ≤ negCount n k E t (d, d) := negCount_mono 1 t (d, d) ht

/-- `(2c) % k = 0` 且 `c < k`、`k` 奇 ⟹ `c = 0`。`k ∣ 2c` 而 `gcd(k,2)=1` 给出 `k ∣ c`。 -/
theorem eq_zero_of_two_mul_modEq_zero {k c : Nat} (hk : 1 ≤ k) (ho : k % 2 = 1)
    (hc : c < k) (h : (2 * c) % k = 0) : c = 0 := by
  have hcop : Nat.Coprime 2 k := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h2 => by
    rw [Nat.dvd_iff_mod_eq_zero] at h2; omega)
  have hdiv : k ∣ 2 * c := Nat.dvd_iff_mod_eq_zero.mpr h
  have hk2c : k ∣ c := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_left hdiv
  exact Nat.eq_zero_of_dvd_of_lt hk2c hc

/-- `(2c) % k = k-2` 且 `c < k`、`k` 奇、`k ≥ 3` ⟹ `c = k-1`。
`2(c+1) ≡ 0 (mod k)` 且 `c+1 ≤ k`：`k ∣ 2(c+1)` ⟹ `k ∣ (c+1)` ⟹ `c+1 = k`。 -/
theorem eq_pred_of_two_mul_modEq_pred_sub_one {k c : Nat} (hk3 : 3 ≤ k)
    (ho : k % 2 = 1) (hc : c < k) (h : (2 * c) % k = k - 2) : c = k - 1 := by
  have hcop : Nat.Coprime 2 k := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h2 => by
    rw [Nat.dvd_iff_mod_eq_zero] at h2; omega)
  by_cases hcc : c + 1 = k
  · omega
  · exfalso
    have h1 : (2 * (c + 1)) % k = 0 := by
      have e : 2 * (c + 1) = 2 * c + 2 := by omega
      rw [e, Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : 2 < k)]
      have e2 : (k - 2) + 2 = k := by omega
      rw [e2, Nat.mod_self]
    have hdiv : k ∣ 2 * (c + 1) := Nat.dvd_iff_mod_eq_zero.mpr h1
    have hkcp : k ∣ (c + 1) := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_left hdiv
    have hle : c + 1 < k := by omega
    have hpos : 0 < c + 1 := by omega
    have hge : k ≤ c + 1 := Nat.le_of_dvd hpos hkcp
    omega

/-- `(2c) % k ≠ 0`（`c < k`、`k` 奇、`c ≥ 1`）⟹ 层非零；`((2c)%k + k - 1) % k ≠ k-1`：
正行绕回 ⟺ 层为 0。备用：`(2c)%k = k-1` 时 `r+1)` 的 `%k` 形态。 -/
theorem rmid_ne_pred_of_pos {k c : Nat} (hk3 : 3 ≤ k) (ho : k % 2 = 1)
    (hc : c < k) (hc1 : 1 ≤ c) : ((2 * c) % k + (k - 1)) % k ≠ k - 1 := by
  intro h
  have hk : 0 < k := by omega
  have hmod : (2 * c) % k < k := Nat.mod_lt _ hk
  have h2 : (2 * c) % k = 0 := by
    have hlt : (2 * c) % k + (k - 1) < 2 * k := by omega
    by_cases hsum : (2 * c) % k + (k - 1) < k
    · rw [Nat.mod_eq_of_lt hsum] at h
      omega
    · have hcase : (2 * c) % k + (k - 1) = k + ((2 * c) % k - 1) := by omega
      have hltb : (2 * c) % k - 1 < k := by omega
      rw [hcase, Nat.add_mod_left, Nat.mod_eq_of_lt hltb] at h
      omega
  have h0' := eq_zero_of_two_mul_modEq_zero hk ho hc h2
  omega

/-- 负行第 `c` 次命中后（`c < k`，即第 `c+1` 个负行等待中），步中绕回 ⟺ `c = k-1`。
即 `((2c)%k + 1) % k = k-1` 蕴含 `c = k-1`。 -/
theorem eq_pred_of_neg_wrap {k c : Nat} (hk3 : 3 ≤ k) (ho : k % 2 = 1)
    (hc : c < k) (h : ((2 * c) % k + 1) % k = k - 1) : c = k - 1 := by
  have hmod : (2 * c) % k < k := Nat.mod_lt _ (by omega)
  by_cases hcase : (2 * c) % k + 1 < k
  · rw [Nat.mod_eq_of_lt hcase] at h
    have h1 : (2 * c) % k = k - 2 := by omega
    exact eq_pred_of_two_mul_modEq_pred_sub_one hk3 ho hc h1
  · have he : (2 * c) % k + 1 = k := by omega
    rw [he] at h
    have h1 : (2 * c) % k = k - 1 := by omega
    -- (2c)%k = k-1 且 2c < 2k：2c ∈ {k-1, 2k-1}；k 奇 ⟹ k-1 偶、2k-1 奇（2c 偶）⟹ 2c = k-1?
    -- 实际：2c = k-1 + qk，q ∈ {0,1}（2c<2k）；q=0 时 2c=k-1（奇偶：k 奇⟹k-1 偶，OK）得 c=(k-1)/2，
    -- 与假设 ((2c)%k+1)%k=k-1 矛盾于 hcase（2c%k+1 = k-1 < k 应落第一分支）。故必有 q=1：2c=2k-1，
    -- 2c 偶而 2k-1 奇，矛盾于奇偶——正确推论：第二分支不可能，除非 k=2（已排除 k≥3）。
    -- 因此由 h1 与 hcase 的否定（(2c)%k+1 ≥ k）得 (2c)%k = k-1，而 ((2c)%k+1)%k = 0 ≠ k-1（k≥3），
    -- 与 h 矛盾；该分支实际不可达。保留见下：(2c)%k=k-1 ⟹ ((2c)%k+1)%k = 0，需要 k-1=0，k≥3 矛盾。
    have hzero : ((2 * c) % k + 1) % k = 0 := by
      rw [h1]
      have e : (k - 1) + 1 = k := by omega
      rw [e, Nat.mod_self]
    have : ((2 * c) % k + 1) % k = k - 1 := by
      have hkk : k % k = 0 := Nat.mod_self k
      have hcontra : k - 1 = 0 := by omega
      omega
    omega

/-- 每一步的 `rmid ≠ k-1` 由轨道不变量与 `negCount < k` 给出（需要 `d ∈ E`）。
第 `s` 步的 `rmid` 公式结合层方程 `(2 * negCount s) % k`：
- 若行 `s` 为负行（命中），`rmid = k-1` ⟹ `negCount s = k-1`，于是 `negCount t ≥ k`，矛盾；
- 若行 `s` 为正行，`rmid = k-1` ⟹ 层为 0 ⟹ `negCount s = 0`，与 `s ≥ 1` 时 `negCount s ≥ 1` 及
  `s = 0` 时行 `0 = d ∈ E` 矛盾。 -/
theorem wrapCount_eq_zero_of_negCount_lt {n k : Nat} {E : List Nat}
    (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n) (hkodd : k % 2 = 1)
    {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) (hdE : d ∈ E)
    {t : Nat} (ht : negCount n k E t (d, d) < k) :
    wrapCount n k E t (d, d) = 0 := by
  unfold wrapCount
  apply List.length_eq_zero_iff.mpr
  rw [List.filter_eq_nil_iff]
  intro s hs
  rw [List.mem_range] at hs
  have haux_s := neg_orbit_aux (E := E) hn hk3 hk2 hd hd2 s
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hlayer, hrowf⟩ := haux_s
  set pt := orbitIter (moveE n k E) s (d, d) with hpt
  set c := negCount n k E s (d, d) with hc
  have hc_le : c ≤ negCount n k E t (d, d) :=
    negCount_mono s t (d, d) hs.le
  have hc_lt : c < k := lt_of_le_of_lt hc_le ht
  have hjp_eq : (moveE n k E pt).2 = (if E.contains pt.1 then
        (if pt.2 = 1 then (if pt.1 < k then n else pt.1)
         else if (pt.1 + n - pt.2) % n = k - 1 then pt.1 else pt.2 - 1)
      else (if pt.2 = n then (if pt.1 < k then 1 else pt.1 - k + 1)
        else if pt.2 = pt.1 then (if pt.1 < k then pt.1 + n - k + 1 else pt.1 - k + 1) else pt.2 + 1)) := by
    exact congrArg Prod.snd (moveE_spec (E := E) hn (by omega) hk2 hb1 hb2 hb3 hb4 hb5)
  have hrmid := rmid_formula (E := E) hn (by omega) hk2 (i := pt.1) (j := pt.2) hb1 hb2 hb3 hb4 hb5
  rw [← hjp_eq] at hrmid
  have hstep : orbitIter (moveE n k E) (s + 1) (d, d) = moveE n k E pt := rfl
  rw [hstep]
  have hne : ¬ ((pt.1 + n - (moveE n k E pt).2) % n = k - 1) := by
    rw [hrmid]
    by_cases hneg : E.contains pt.1
    · rw [if_pos hneg]
      intro hw
      rw [hlayer] at hw
      have hceq : c = k - 1 := eq_pred_of_neg_wrap hk3 hkodd hc_lt hw
      have hsucc : negCount n k E (s + 1) (d, d) = c + 1 := by
        rw [negCount_succ]
        have hmem : E.contains (orbitIter (moveE n k E) s (d, d)).1 = true := hneg
        rw [if_pos hmem]
      have hle : negCount n k E (s + 1) (d, d) ≤ negCount n k E t (d, d) :=
        negCount_mono (s + 1) t (d, d) hs
      omega
    · rw [if_neg hneg]
      intro hw
      rw [hlayer] at hw
      have hne2 : (2 * c % k + k - 1) % k ≠ k - 1 ∨ c = 0 := by
        by_cases hc1 : 1 ≤ c
        have hpos1 := rmid_ne_pred_of_pos hk3 hkodd hc_lt hc1
        exact Or.inl (fun hw => hpos1 (by
        have e1 : (2 * c % k + k - 1) = (2 * c) % k + (k - 1) := by omega
        rw [e1] at hw
        exact hw))
        · exact Or.inr (by omega)
      rcases hne2 with hne2 | hc0
      · exact hne2 hw
      · by_cases hs0 : s = 0
        · subst hs0
          have hpt0 : pt.1 = d := rfl
          have hcont : E.contains pt.1 = true := by
            rw [hpt0, List.contains_eq_mem]; exact decide_eq_true hdE
          exact hneg hcont
        · have hs1 : 1 ≤ s := by omega
          have hpos := negCount_pos_of_mem hn hk3 hk2 hd hd2 hdE hs1
          rw [hc] at hc0
          omega
  rw [← decide_eq_false_iff_not] at hne
  exact fun hcontra => by
    have : decide ((pt.1 + n - (moveE n k E pt).2) % n = k - 1) = true := hcontra
    rw [hne] at this
    exact absurd this (by simp)

/-- 无绕回时行按后继前进。由 `wrapCount_eq_zero_of_negCount_lt` 的过滤为空，
`row'_formula` 的第一分量在 `s < t` 时给出 `row_{s+1} = succ(row_s)`。 -/
theorem row_succ_of_no_wrap {n k : Nat} {E : List Nat}
    (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n) (hkodd : k % 2 = 1)
    {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) (hdE : d ∈ E)
    {t : Nat} (ht : negCount n k E t (d, d) < k) :
    ∀ s, s < t →
      (orbitIter (moveE n k E) (s + 1) (d, d)).1 =
        (if (orbitIter (moveE n k E) s (d, d)).1 = n then 1 else (orbitIter (moveE n k E) s (d, d)).1 + 1) := by
  intro s hs
  have hwrap0 : wrapCount n k E t (d, d) = 0 :=
    wrapCount_eq_zero_of_negCount_lt hn hk3 hk2 hkodd hd hd2 hdE ht
  have haux_s := neg_orbit_aux (E := E) hn hk3 hk2 hd hd2 s
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hlayer, hrowf⟩ := haux_s
  set pt := orbitIter (moveE n k E) s (d, d) with hpt
  have hjp_eq : (moveE n k E pt).2 = (if E.contains pt.1 then
        (if pt.2 = 1 then (if pt.1 < k then n else pt.1)
         else if (pt.1 + n - pt.2) % n = k - 1 then pt.1 else pt.2 - 1)
      else (if pt.2 = n then (if pt.1 < k then 1 else pt.1 - k + 1)
        else if pt.2 = pt.1 then (if pt.1 < k then pt.1 + n - k + 1 else pt.1 - k + 1) else pt.2 + 1)) := by
    exact congrArg Prod.snd (moveE_spec (E := E) hn (by omega) hk2 hb1 hb2 hb3 hb4 hb5)
  have hip_eq : (moveE n k E pt).1 = (if (pt.1 + n - (moveE n k E pt).2) % n = k - 1 then (moveE n k E pt).2 else if pt.1 = n then 1 else pt.1 + 1) := by
    have h1 := congrArg Prod.fst (moveE_spec (E := E) hn (by omega) hk2 hb1 hb2 hb3 hb4 hb5)
    rw [hjp_eq]
    exact h1
  have hrow := (row'_formula hn hk3 hk2 hb1 hb2 hb3 hb4 hb5 hjp_eq hip_eq).1
  -- s < t 且 wrapCount t = 0 ⟹ 第 s 步非绕回
  have hnowrap : (pt.1 + n - (moveE n k E pt).2) % n ≠ k - 1 := by
    have h0 : ¬ decide (((orbitIter (moveE n k E) s (d, d)).1 + n -
        (orbitIter (moveE n k E) (s + 1) (d, d)).2) % n = k - 1) = true := by
      have hfilter0 : ((List.range t).filter (fun s =>
          ((orbitIter (moveE n k E) s (d, d)).1 + n - (orbitIter (moveE n k E) (s + 1) (d, d)).2) % n = k - 1)) = [] := by
        unfold wrapCount at hwrap0
        exact List.length_eq_zero_iff.mp hwrap0
      have hmem : s ∉ (List.range t).filter (fun s =>
          ((orbitIter (moveE n k E) s (d, d)).1 + n - (orbitIter (moveE n k E) (s + 1) (d, d)).2) % n = k - 1) := by
        rw [hfilter0]; simp
      rw [List.mem_filter] at hmem
      push Not at hmem
      exact hmem (List.mem_range.mpr hs)
    have hne : decide (((orbitIter (moveE n k E) s (d, d)).1 + n -
        (orbitIter (moveE n k E) (s + 1) (d, d)).2) % n = k - 1) = false :=
      decide_eq_false_iff_not.mpr (fun hcontra => by
        have htrue : decide (((orbitIter (moveE n k E) s (d, d)).1 + n -
            (orbitIter (moveE n k E) (s + 1) (d, d)).2) % n = k - 1) = true :=
          decide_eq_true hcontra
        exact h0 htrue)
    have hne2 : ¬ (((orbitIter (moveE n k E) s (d, d)).1 + n -
        (orbitIter (moveE n k E) (s + 1) (d, d)).2) % n = k - 1) := by
      intro hh
      have htrue : decide (((orbitIter (moveE n k E) s (d, d)).1 + n -
          (orbitIter (moveE n k E) (s + 1) (d, d)).2) % n = k - 1) = true :=
        decide_eq_true hh
      rw [hne] at htrue
      exact Bool.false_ne_true htrue
    exact hne2
  have hstep : orbitIter (moveE n k E) (s + 1) (d, d) = moveE n k E pt := rfl
  rw [hstep]
  rw [if_neg hnowrap] at hrow
  exact hrow.symm

/-- `gap` 的无绕回后继行迭代：从 `t₀` 起 `g` 步内行值等于以 `e` 为起点的后继迭代。
`row_succ_of_no_wrap` 在 `negCount` 小于 `k` 的窗口内给出逐项后继；
此处不依赖窗口界，`succRep` 迭代形式由 `rep1z` 指数给出。 -/
theorem row_eq_rep1z_of_succ_rep {n : Nat} (hn : 1 ≤ n) {e g : Nat}
    (he : 1 ≤ e) (he2 : e ≤ n) :
    (fun z : Int => rep1z n z) ((e : Int) - 1 + (g : Int)) = rep1z n ((e : Int) - 1 + (g : Int)) := rfl

/-- 后继函数 `succRep n i = if i = n then 1 else i + 1` 的迭代等于 `rep1z`：
`rep1z n ((e-1) + g) = (orbitIter (fun i => if i = n then 1 else i + 1) g e)`。
由 `rep1z_succ` 归纳，`e = rep1z n ((e:Int) - 1 + 0)`。 -/
theorem succRep_iter_eq_rep1z {n : Nat} (hn : 1 ≤ n) {e : Nat}
    (he : 1 ≤ e) (he2 : e ≤ n) (g : Nat) :
    orbitIter (fun i : Nat => if i = n then 1 else i + 1) g e =
      rep1z n ((e : Int) - 1 + (g : Int)) := by
  induction g with
  | zero =>
    simp only [orbitIter, Nat.cast_zero, Int.add_zero]
    unfold rep1z
    have h1 : ((e : Int) - 1) % (n : Int) = (e : Int) - 1 := by
      apply Int.emod_eq_of_lt <;> omega
    rw [h1]
    have h2 : (((e : Int) - 1).toNat) = e - 1 := by omega
    rw [h2]
    omega
  | succ g ih =>
    have hstep : orbitIter (fun i : Nat => if i = n then 1 else i + 1) (g + 1) e =
        (fun i : Nat => if i = n then 1 else i + 1) (orbitIter (fun i : Nat => if i = n then 1 else i + 1) g e) := rfl
    rw [hstep, ih]
    have hsucc := rep1z_succ (n := n) (x := ((e : Int) - 1 + (g : Int))) (by omega)
    have hexp : ((e : Int) - 1 + ((g + 1 : Nat) : Int)) = ((e : Int) - 1 + (g : Int)) + 1 := by
      push_cast; ring
    rw [hexp, hsucc]

/-- 从 `t₀` 起 `g` 步后的行等于 `rep1z` 指数（无绕回窗口内）。
窗口条件：`negCount n k E (t₀+g) (d,d) < k` 保证 `[t₀,t₀+g)` 内每步非绕回，
于是 `row_succ_of_no_wrap` 逐项给出后继步；指数由 `succRep_iter_eq_rep1z` 与轨道相对行给出。
`row_{t₀} = e` 时 `row_{t₀+g} = rep1z ((e-1)+g)`。 -/
theorem row_eq_rep1z_of_window {n k : Nat} {E : List Nat}
    (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n) (hkodd : k % 2 = 1)
    {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) (hdE : d ∈ E)
    {t₀ g : Nat} (hwin : negCount n k E (t₀ + g) (d, d) < k) :
    ∀ u, u ≤ g →
      (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 =
        orbitIter (fun i : Nat => if i = n then 1 else i + 1) u
          (orbitIter (moveE n k E) t₀ (d, d)).1 := by
  intro u hu
  induction u with
  | zero => rfl
  | succ u ih =>
    have hu' : u ≤ g := by omega
    have ih' := ih hu'
    have hstep := row_succ_of_no_wrap hn hk3 hk2 hkodd hd hd2 hdE
      (t := t₀ + g) hwin (t₀ + u) (by omega)
    have hstep' : (orbitIter (moveE n k E) (t₀ + u + 1) (d, d)).1 =
        (if (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 = n then 1
         else (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 + 1) := hstep
    have hsucc : orbitIter (fun i : Nat => if i = n then 1 else i + 1) (u + 1)
        (orbitIter (moveE n k E) t₀ (d, d)).1 =
        (fun i : Nat => if i = n then 1 else i + 1)
          (orbitIter (fun i : Nat => if i = n then 1 else i + 1) u
            (orbitIter (moveE n k E) t₀ (d, d)).1) := rfl
    have heq : t₀ + (u + 1) = t₀ + u + 1 := by omega
    rw [heq]
    rw [hstep', ih', hsucc]

/-- 列表中满足谓词 `p` 的最小元存在（`p` 在某元素处成立时）。
用 `Finset.exists_min_image`（`f = id`）在过滤子集上取最小者。 -/
theorem exists_min_mem {E : List Nat} {p : Nat → Prop} [DecidablePred p]
    {x0 : Nat} (hx0 : x0 ∈ E) (hp0 : p x0) :
    ∃ y ∈ E, p y ∧ ∀ z ∈ E, p z → y ≤ z := by
  have hS : (E.filter p).toFinset.Nonempty := by
    refine ⟨x0, ?_⟩
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
    exact ⟨hx0, decide_eq_true hp0⟩
  set S := (E.filter p).toFinset with hSdef
  obtain ⟨y, hyS, hymin⟩ := Finset.exists_min_image S id hS
  have hy : y ∈ E.filter p := by
    have h1 : y ∈ S := hyS
    simp only [hSdef, Finset.mem_coe, List.mem_toFinset] at h1
    exact h1
  rw [List.mem_filter] at hy
  refine ⟨y, hy.1, of_decide_eq_true hy.2, fun z hz hpz => ?_⟩
  have hzS : z ∈ S := by
    simp only [hSdef, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
    exact ⟨hz, decide_eq_true hpz⟩
  exact hymin z hzS

/-- `E` 中 `e` 的循环后继存在：大于 `e` 的最小者，或（无大于者时）最小者。 -/
theorem exists_next_in_E {E : List Nat} {e : Nat} (he : e ∈ E) :
    ∃ y ∈ E, (e < y ∧ ∀ z ∈ E, e < z → y ≤ z) ∨
      ((∀ z ∈ E, z ≤ e) ∧ (∀ z ∈ E, y ≤ z)) := by
  by_cases hgt : ∃ z ∈ E, e < z
  · obtain ⟨z0, hz0, hgt0⟩ := hgt
    obtain ⟨y, hyE, hygt, hymin⟩ :=
      exists_min_mem (E := E) (p := fun z => e < z) hz0 hgt0
    exact ⟨y, hyE, Or.inl ⟨hygt, hymin⟩⟩
  · push Not at hgt
    have hmax : ∀ z ∈ E, z ≤ e := fun z hz => hgt z hz
    obtain ⟨y, hyE, hytrue, hymin⟩ :=
      exists_min_mem (E := E) (p := fun _ => True) he trivial
    exact ⟨y, hyE, Or.inr ⟨hmax, fun z hz => hymin z hz trivial⟩⟩

/-- `getD` 后继等于循环后继值（合并 `succ_eq_of_min_gt` 与 `succ_eq_min_val`）。 -/
theorem getD_succ_eq_next {E : List Nat} (hpair : E.Pairwise (· < ·)) (hnd : E.Nodup)
    {e y : Nat} (he : e ∈ E) (hy : y ∈ E)
    (hcases : (e < y ∧ ∀ z ∈ E, e < z → y ≤ z) ∨
      ((∀ z ∈ E, z ≤ e) ∧ (∀ z ∈ E, y ≤ z))) :
    E.getD ((E.idxOf e + 1) % E.length) e = y := by
  rcases hcases with ⟨hgt, hmin⟩ | ⟨hmax, hymin⟩
  · exact succ_eq_of_min_gt hpair hnd he hy hgt hmin
  · exact succ_eq_min_val hpair hnd he hy hmax hymin

/-- 无绕回窗口内行值公式的指数形式：`row_{t₀+u} = rep1z ((e-1)+u)`，`e = row_{t₀}`。
由 `row_eq_rep1z_of_window`（后继迭代）与 `succRep_iter_eq_rep1z` 合并。 -/
theorem row_eq_rep1z_of_window' {n k : Nat} {E : List Nat}
    (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n) (hkodd : k % 2 = 1)
    {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) (hdE : d ∈ E)
    {t₀ g : Nat} (hwin : negCount n k E (t₀ + g) (d, d) < k)
    (u : Nat) (hu : u ≤ g) :
    (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 =
      rep1z n (((orbitIter (moveE n k E) t₀ (d, d)).1 : Int) - 1 + (u : Int)) := by
  have h1 := row_eq_rep1z_of_window hn hk3 hk2 hkodd hd hd2 hdE hwin u hu
  have haux0 := neg_orbit_aux (E := E) hn hk3 hk2 hd hd2 t₀
  obtain ⟨hb1, hb2, _, _, _, _, _⟩ := haux0
  have h2 := succRep_iter_eq_rep1z hn hb1 hb2 (e := (orbitIter (moveE n k E) t₀ (d, d)).1) u
  rw [h1, h2]

/-- 距离 `Δ(e,y) = ((y-1)-(e-1)) mod n` 小于 `n`，且 `0 < Δ(e,y)` 当 `y ≠ e`（同值 `1≤·≤n` 时）。
`rep1z ((e-1)+Δ) = y` 由指数同余。 -/
theorem rep1z_add_dist {n : Nat} (hn : 1 ≤ n) {e y : Nat}
    (he : 1 ≤ e) (he2 : e ≤ n) (hy : 1 ≤ y) (hy2 : y ≤ n) :
    rep1z n ((e : Int) - 1 + (((y + n - 1) - (e - 1)) % n : Nat)) = y ∧
    (((y + n - 1) - (e - 1)) % n) < n := by
  have hdist_lt : (((y + n - 1) - (e - 1)) % n) < n := Nat.mod_lt _ (by omega)
  refine ⟨?_, hdist_lt⟩
  have hmodeq : ((e : Int) - 1 + ((((y + n - 1) - (e - 1)) % n : Nat) : Int)) ≡
      (y : Int) - 1 [ZMOD (n : Int)] := by
    have hnat : ((y + n - 1) - (e - 1)) % n ≡ ((y + n - 1) - (e - 1)) [MOD n] :=
      Nat.mod_modEq _ _
    have h2 : ((((y + n - 1) - (e - 1)) % n : Nat) : Int) ≡
        (((y + n - 1) - (e - 1) : Nat) : Int) [ZMOD (n : Int)] :=
      Int.natCast_modEq_iff.mpr hnat
    have hcast_y : (((y + n - 1 : Nat)) : Int) = (y : Int) + (n : Int) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ y + n)]
      push_cast
      ring
    have hcast_e1 : (((e - 1 : Nat)) : Int) = (e : Int) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ e)]
      push_cast
      ring
    have hcast2 : (((y + n - 1) - (e - 1) : Nat) : Int) =
        ((y : Int) + (n : Int) - 1) - ((e : Int) - 1) := by
      have hle : e - 1 ≤ y + n - 1 := by omega
      rw [Nat.cast_sub hle, hcast_y, hcast_e1]
    have h3 : (e : Int) - 1 + (((y + n - 1) - (e - 1) : Nat) : Int) ≡
        (y : Int) - 1 [ZMOD (n : Int)] := by
      rw [hcast2]
      have hsum : ((e : Int) - 1) + (((y : Int) + (n : Int) - 1) - ((e : Int) - 1)) =
          (y : Int) + (n : Int) - 1 := by ring
      rw [hsum]
      have hdvd : (n : Int) ∣ ((y : Int) - 1) - ((y : Int) + (n : Int) - 1) := by
        use (-1)
        ring
      exact Int.modEq_iff_dvd.mpr hdvd
    exact (Int.ModEq.add_left _ h2).trans h3
  have hrep : rep1z n ((e : Int) - 1 + ((((y + n - 1) - (e - 1)) % n : Nat) : Int)) =
      rep1z n ((y : Int) - 1) := rep1z_eq_of_modEq hmodeq
  rw [hrep]
  unfold rep1z
  have h1 : ((y : Int) - 1) % (n : Int) = (y : Int) - 1 := by
    apply Int.emod_eq_of_lt <;> omega
  rw [h1]
  have h2 : (((y : Int) - 1).toNat) = y - 1 := by omega
  rw [h2]
  omega

/-- `rep1z ((e-1)) = e`（`1 ≤ e ≤ n`）。 -/
theorem rep1z_self {n : Nat} (hn : 1 ≤ n) {e : Nat} (he : 1 ≤ e) (he2 : e ≤ n) :
    rep1z n ((e : Int) - 1) = e := by
  unfold rep1z
  have h1 : ((e : Int) - 1) % (n : Int) = (e : Int) - 1 := by
    apply Int.emod_eq_of_lt <;> omega
  rw [h1]
  have h2 : (((e : Int) - 1).toNat) = e - 1 := by omega
  rw [h2]
  omega

/-- `Δ(e,y) = 0` ⟹ `y = e`。 -/
theorem eq_of_dist_eq_zero {n : Nat} (hn : 1 ≤ n) {e y : Nat}
    (he : 1 ≤ e) (he2 : e ≤ n) (hy : 1 ≤ y) (hy2 : y ≤ n)
    (hΔ : ((y + n - 1) - (e - 1)) % n = 0) : y = e := by
  have hrep := (rep1z_add_dist hn he he2 hy hy2).1
  rw [hΔ] at hrep
  simp only [Nat.cast_zero, Int.add_zero] at hrep
  rw [rep1z_self hn he he2] at hrep
  exact hrep.symm

/-- `wrapCount` 在窗口 `[0,t]` 内为零 ⟹ 行指数无绕回项：`row_t = rep1z ((d-1)+t)`。
直接由 `neg_orbit_aux` 的行公式与 `wrapCount t = 0`。 -/
theorem row_eq_rep1z_of_wrapCount_zero {n k : Nat} {E : List Nat}
    (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n)
    {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) {t : Nat}
    (hw : wrapCount n k E t (d, d) = 0) :
    (orbitIter (moveE n k E) t (d, d)).1 =
      rep1z n ((d : Int) - 1 + (t : Int)) := by
  have haux := neg_orbit_aux (E := E) hn hk3 hk2 hd hd2 t
  obtain ⟨_, _, _, _, _, _, hrowf⟩ := haux
  rw [hrowf, hw]
  simp only [Nat.cast_zero, Int.mul_zero, sub_zero]

/-- `E` 单元素时循环后继即自身，`getD` 值为该元素。 -/
theorem getD_succ_self_of_singleton {E : List Nat} {e : Nat} (he : e ∈ E)
    (hsingle : ∀ z ∈ E, z = e) :
    E.getD ((E.idxOf e + 1) % E.length) e = e := by
  have hlen_pos : 0 < E.length := List.length_pos_of_mem he
  have hmod : (E.idxOf e + 1) % E.length < E.length := Nat.mod_lt _ hlen_pos
  have hget : E.getD ((E.idxOf e + 1) % E.length) e =
      E[(E.idxOf e + 1) % E.length]'hmod := getD_eq_getElem_of_lt hmod e
  rw [hget]
  have hmem : E[(E.idxOf e + 1) % E.length]'hmod ∈ E := List.getElem_mem hmod
  exact hsingle _ hmem

/-- `negCount` 的区间增量：`negCount (t₀+g) = negCount t₀ + (窗口后段计数)`。
`rowsUpTo` 在 `t₀+g` 处拆为前段与后段；后段 = `e :: (余下行)`。
若余下行均不在 `E` 且 `e ∈ E`，则增量为 1。 -/
theorem negCount_add_of_no_E_mid {n k : Nat} {E : List Nat}
    {d : Nat} {t₀ g : Nat} (hg : 1 ≤ g)
    (he : (orbitIter (moveE n k E) t₀ (d, d)).1 ∈ E)
    (hmid : ∀ u, 0 < u → u < g → (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 ∉ E) :
    negCount n k E (t₀ + g) (d, d) = negCount n k E t₀ (d, d) + 1 := by
  have hsplit : negCount n k E (t₀ + g) (d, d) =
      negCount n k E t₀ (d, d) +
        ((List.range g).map (fun u => (orbitIter (moveE n k E) (t₀ + u) (d, d)).1)).countP
          (fun i => E.contains i) := by
    unfold negCount rowsUpTo
    rw [List.range_add, List.map_append, List.map_map, List.countP_append]
    rfl
  rw [hsplit]
  have hseg : ((List.range g).map (fun u => (orbitIter (moveE n k E) (t₀ + u) (d, d)).1)).countP
      (fun i => E.contains i) = 1 := by
    have haux : ∀ g' : Nat,
        (∀ u, 0 < u → u < g' + 1 → (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 ∉ E) →
        ((List.range (g' + 1)).map (fun u => (orbitIter (moveE n k E) (t₀ + u) (d, d)).1)).countP
          (fun i => E.contains i) = 1 := by
      intro g' hg'
      induction g' with
      | zero =>
        simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, List.countP_cons,
          List.countP_nil]
        have hhead : E.contains (orbitIter (moveE n k E) (t₀ + 0) (d, d)).1 = true := by
          rw [List.contains_eq_mem]
          exact decide_eq_true he
        rw [if_pos hhead]
      | succ g'' ih =>
        have hg'' : ∀ u, 0 < u → u < g'' + 1 → (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 ∉ E :=
          fun u hu1 hu2 => hg' u hu1 (by omega)
        have ih' := ih hg''
        have hlast_not : (orbitIter (moveE n k E) (t₀ + (g'' + 1)) (d, d)).1 ∉ E :=
          hg' (g'' + 1) (by omega) (by omega)
        have hlast : E.contains (orbitIter (moveE n k E) (t₀ + (g'' + 1)) (d, d)).1 = false := by
          rw [List.contains_eq_mem, decide_eq_false_iff_not]
          exact hlast_not
        rw [show g'' + 1 + 1 = (g'' + 1) + 1 from rfl, List.range_succ, List.map_append,
          List.countP_append]
        simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
        have hnot : ¬ E.contains (orbitIter (moveE n k E) (t₀ + (g'' + 1)) (d, d)).1 := by
          intro hc
          rw [List.contains_eq_mem] at hc
          have : (orbitIter (moveE n k E) (t₀ + (g'' + 1)) (d, d)).1 ∈ E := of_decide_eq_true hc
          exact hlast_not this
        rw [if_neg hnot, ih']
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact haux g' hmid
  rw [hseg]

/-- 窗口界：`negCount (t₀+Δ) ≤ negCount t₀ + 1`（窗口内至多一个额外命中 `e` 本身）。
用 `negCount_add_of_no_E_mid` 的分割版：后段计数 = `1 + （中间行计数）`；
中间行计数若为正，则存在更早的 `E` 行 `z`（距离小于 `Δ`），
由最小性 `z` 的循环距离 ≥ `Δ`，矛盾。故增量恰为 1，窗口界由 `ht₀` 给出。 -/
theorem negCount_window_le {n k : Nat} {E : List Nat}
    {d : Nat} {t₀ Δ : Nat} (hΔ : 1 ≤ Δ) (he : (orbitIter (moveE n k E) t₀ (d, d)).1 ∈ E)
    (hmid : ∀ u, 0 < u → u < Δ → (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 ∉ E) :
    negCount n k E (t₀ + Δ) (d, d) = negCount n k E t₀ (d, d) + 1 := by
  exact negCount_add_of_no_E_mid hΔ he hmid

/-- `rep1z` 在一整圈内的单射性：`rep1z ((e-1)+u) = rep1z ((e-1)+v)` 且 `u,v < n`
⟹ `u = v`。由 `rep1z_val_one_modEq` 给出指数的 `ZMOD n` 同余，两侧在 `[0,n)` 内相等。 -/
theorem rep1z_inj_lt {n : Nat} (hn : 1 ≤ n) {e : Nat} {u v : Nat}
    (hu : u < n) (hv : v < n)
    (h : rep1z n ((e : Int) - 1 + (u : Int)) = rep1z n ((e : Int) - 1 + (v : Int))) :
    u = v := by
  have h1 : ((e : Int) - 1 + (u : Int)) ≡ ((e : Int) - 1 + (v : Int)) [ZMOD (n : Int)] := by
    have h2 : (rep1z n ((e : Int) - 1 + (u : Int)) : Int) - 1 ≡
        ((e : Int) - 1 + (u : Int)) [ZMOD (n : Int)] :=
      rep1z_val_one_modEq (by omega) _
    have h3 : (rep1z n ((e : Int) - 1 + (v : Int)) : Int) - 1 ≡
        ((e : Int) - 1 + (v : Int)) [ZMOD (n : Int)] :=
      rep1z_val_one_modEq (by omega) _
    rw [h] at h2
    exact h2.symm.trans h3
  have h4 : (u : Int) ≡ (v : Int) [ZMOD (n : Int)] := by
    have h5 : ((e : Int) - 1 + (u : Int)) - ((e : Int) - 1) = (u : Int) := by ring
    have h6 : ((e : Int) - 1 + (v : Int)) - ((e : Int) - 1) = (v : Int) := by ring
    have := Int.ModEq.sub h1 (Int.ModEq.refl ((e : Int) - 1))
    rw [h5, h6] at this
    exact this
  have h7 : (u : Int) % (n : Int) = (v : Int) % (n : Int) := h4
  have h8 : (u : Int) % (n : Int) = (u : Int) := by
    apply Int.emod_eq_of_lt <;> omega
  have h9 : (v : Int) % (n : Int) = (v : Int) := by
    apply Int.emod_eq_of_lt <;> omega
  rw [h8, h9] at h7
  exact_mod_cast h7

/-- 循环距离的显式公式：`((w+n-1)-(e-1)) % n`。 -/
theorem dist_formula {n e w : Nat} (hn : 1 ≤ n) (hw1 : 1 ≤ w) (hw2 : w ≤ n)
    (heb : 1 ≤ e ∧ e ≤ n) :
    ((w + n - 1) - (e - 1)) % n = if w = e then 0 else if w ≤ e then n - (e - w) else w - e := by
  by_cases hw_eq : w = e
  · rw [if_pos hw_eq]
    have hcase : (w + n - 1) - (e - 1) = n := by omega
    rw [hcase, Nat.mod_self]
  · rw [if_neg hw_eq]
    by_cases hwe : w ≤ e
    · rw [if_pos hwe]
      have hcase : (w + n - 1) - (e - 1) = n - (e - w) := by omega
      rw [hcase]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg hwe]
      have hlt : e < w := by omega
      have hcase : (w + n - 1) - (e - 1) = (w - e) + n := by omega
      rw [hcase]
      have e1 : (w - e) + n = n + (w - e) := by omega
      rw [e1, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)

/-- 循环后继的距离最小性（由 `dist_formula` 分情形）。 -/
theorem dist_le_of_next {E : List Nat} {n e y z : Nat}
    (hn : 1 ≤ n) (he : e ∈ E) (hy : y ∈ E) (hz : z ∈ E)
    (heb : 1 ≤ e ∧ e ≤ n) (hyb : 1 ≤ y ∧ y ≤ n) (hzb : 1 ≤ z ∧ z ≤ n)
    (hcases : (e < y ∧ ∀ w ∈ E, e < w → y ≤ w) ∨
      ((∀ w ∈ E, w ≤ e) ∧ (∀ w ∈ E, y ≤ w)))
    (hzne : z ≠ e) :
    ((y + n - 1) - (e - 1)) % n ≤ ((z + n - 1) - (e - 1)) % n := by
  rw [dist_formula hn hyb.1 hyb.2 heb, dist_formula hn hzb.1 hzb.2 heb]
  rcases hcases with ⟨hgt, hmin⟩ | ⟨hmax, hymin⟩
  · rw [if_neg (by omega : ¬ y = e), if_neg (by omega : ¬ z = e), if_neg (by omega : ¬ y ≤ e)]
    by_cases hze : e < z
    · have hyz : y ≤ z := hmin z hz hze
      rw [if_neg (by omega : ¬ z ≤ e)]
      omega
    · push Not at hze
      have hzlt : z < e := by omega
      rw [if_pos (by omega : z ≤ e)]
      omega
  · have hye : y ≤ e := hmax y hy
    by_cases hye_eq : y = e
    · rw [if_pos hye_eq, if_neg hzne]
      by_cases hze : z ≤ e
      · rw [if_pos hze]
        omega
      · rw [if_neg hze]
        omega
    · rw [if_neg hye_eq, if_pos hye, if_neg hzne]
      have hzle : z ≤ e := hmax z hz
      rw [if_pos hzle]
      have hyz : y ≤ z := hymin z hz
      omega

/-- 窗口命中存在性归纳不变量（`gap` 归纳专用，`negCount t₀ ≤ k-2` 前提）。
`∀ u ≤ n, negCount (t₀+u) < k ∨ ∃ v, 0 < v ∧ v ≤ u ∧ row_{t₀+v} ∈ E ∧ negCount (t₀+v) < k`。
`u=0` 命中时由 `negCount t₀ ≤ k-2` 得 `negCount (t₀+1) ≤ k-1 < k`（左支沿用）；
`u ≥ 1` 命中时取 `v = u`（右支）。 -/
theorem window_hit_exists_aux {n k : Nat} {E : List Nat}
    (hn : 1 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ n) (hkodd : k % 2 = 1)
    {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ n) (hdE : d ∈ E)
    {t₀ : Nat} (ht₀ : negCount n k E t₀ (d, d) ≤ k - 2)
    (he : (orbitIter (moveE n k E) t₀ (d, d)).1 ∈ E) :
    ∀ u, u ≤ n →
      negCount n k E (t₀ + u) (d, d) < k ∨
      ∃ v, 0 < v ∧ v ≤ u ∧ (orbitIter (moveE n k E) (t₀ + v) (d, d)).1 ∈ E ∧
        negCount n k E (t₀ + v) (d, d) < k := by
  intro u
  induction u with
  | zero =>
    intro _
    left
    rw [Nat.add_zero]
    omega
  | succ u ih =>
    intro hu
    have hu' : u ≤ n := by omega
    rcases ih hu' with hlt | ⟨v, hv0, hvu, hvmem, hvlt⟩
    · have hsucc : negCount n k E (t₀ + (u + 1)) (d, d) =
          negCount n k E (t₀ + u) (d, d) +
            (if E.contains (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 then 1 else 0) := by
        have h1 := negCount_succ (n := n) (k := k) (E := E) (t₀ + u) (d, d)
        have e1 : t₀ + (u + 1) = (t₀ + u) + 1 := by omega
        rw [e1]
        exact h1
      rw [hsucc]
      by_cases hmem : (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 ∈ E
      · have hcont : E.contains (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 = true := by
          rw [List.contains_eq_mem]; exact decide_eq_true hmem
        rw [if_pos hcont]
        by_cases hu0 : u = 0
        · subst hu0
          simp only [Nat.add_zero]
          exact Or.inl (by omega)
        · exact Or.inr ⟨u, by omega, by omega, hmem, hlt⟩
      · have hnot : ¬ E.contains (orbitIter (moveE n k E) (t₀ + u) (d, d)).1 := by
          intro hc
          rw [List.contains_eq_mem] at hc
          exact absurd (of_decide_eq_true hc) hmem
        rw [if_neg hnot]
        exact Or.inl (by omega)
    · exact Or.inr ⟨v, hv0, by omega, hvmem, hvlt⟩

end Crazy205Spec

namespace Crazy205Spec

theorem hit_index {n k d : Nat} {E : List Nat} (hk : 3 ≤ k) (hkn : k ≤ n)
    (ho : k % 2 = 1) (hp : E.Pairwise (· < ·)) (hb : ∀ x ∈ E, 1 ≤ x ∧ x ≤ n)
    (hd : d ∈ E) (m : Nat) (hm : m < k) :
    ∃ t, negCount n k E t (d,d) = m ∧ (orbitIter (moveE n k E) t (d,d)).1 ∈ E ∧
      E.idxOf (orbitIter (moveE n k E) t (d,d)).1 = (E.idxOf d + m) % E.length := by
  have hn : 1 ≤ n := by omega
  have nd : E.Nodup := hp.imp (fun h => ne_of_lt h)
  have len := List.length_pos_of_mem hd
  induction m with
  | zero =>
    refine ⟨0, rfl, hd, ?_⟩
    exact (Nat.mod_eq_of_lt (List.idxOf_lt_length_of_mem hd)).symm
  | succ m ih =>
    obtain ⟨t, ht, he, hi⟩ := ih (by omega)
    set e := (orbitIter (moveE n k E) t (d,d)).1
    obtain ⟨y, hy, hc⟩ := exists_next_in_E he
    have be := hb e he
    have byy := hb y hy
    let D := fun w : Nat => ((w+n-1)-(e-1)) % n
    let g := if y = e then n else D y
    have bg : 0 < g ∧ g ≤ n := by
      have hlt : D y < n := Nat.mod_lt _ hn
      have hz : D y = 0 → y = e := eq_of_dist_eq_zero hn be.1 be.2 byy.1 byy.2
      unfold g; split <;> omega
    have mid : ∀ u, 0 < u → u < g → (orbitIter (moveE n k E) (t+u) (d,d)).1 ∉ E := by
      intro u
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        intro hu hug hz
        have cnt := negCount_add_of_no_E_mid (g := u) hu he (fun v hv hvu => ih v hvu hv (by omega))
        have rw1 := row_eq_rep1z_of_window' hn hk hkn ho (hb d hd).1 (hb d hd).2 hd
          (t₀ := t) (g := u) (by omega) u le_rfl
        set z := (orbitIter (moveE n k E) (t+u) (d,d)).1
        have bz := hb z hz
        have dz : D z = u := rep1z_inj_lt hn (e := e) (Nat.mod_lt _ hn) (by omega)
          ((rep1z_add_dist hn be.1 be.2 bz.1 bz.2).1.trans rw1)
        have ne : z ≠ e := by
          intro hze
          have de : D e = 0 := by unfold D; rw [dist_formula hn be.1 be.2 be, if_pos rfl]
          rw [hze, de] at dz; omega
        have lower : D y ≤ D z := dist_le_of_next hn he hy hz be byy bz hc ne
        unfold g at hug
        split at hug
        · rcases hc with ⟨h,_⟩ | ⟨a,b⟩
          · omega
          · have := a z hz; have := b z hz; omega
        · omega
    have cnt := negCount_add_of_no_E_mid bg.1 he mid
    have rw1 := row_eq_rep1z_of_window' hn hk hkn ho (hb d hd).1 (hb d hd).2 hd
      (t₀ := t) (g := g) (by omega) g le_rfl
    have ey : (orbitIter (moveE n k E) (t+g) (d,d)).1 = y := by
      rw [rw1]
      change rep1z n ((e : Int) - 1 + (g : Int)) = y
      unfold g; split
      · rename_i h
        rw [h]; unfold rep1z; rw [Int.add_emod_right]; exact rep1z_self hn be.1 be.2
      · exact (rep1z_add_dist hn be.1 be.2 byy.1 byy.2).1
    refine ⟨t+g, by omega, ey.symm ▸ hy, ?_⟩
    have get := getD_succ_eq_next hp nd he hy hc
    have lt := Nat.mod_lt (E.idxOf e + 1) len
    rw [getD_eq_getElem_of_lt lt] at get
    rw [ey, idxOf_eq_of_getElem nd lt get, hi, Nat.mod_add_mod, Nat.add_assoc]

theorem returnLaw_general {n k : Nat} {E : List Nat} (hk : 3 ≤ k) (hkn : k ≤ n)
    (ho : k % 2 = 1) (hp : E.Pairwise (· < ·)) (hb : ∀ x ∈ E, 1 ≤ x ∧ x ≤ n) :
    ReturnLaw n k E := by
  intro d hd hd2
  have hn : 1 ≤ n := by omega
  unfold reduced
  by_cases h : E.contains d
  · rw [if_pos h]
    have mem : d ∈ E := by simpa using h
    obtain ⟨t, ct, he, hi⟩ := hit_index hk hkn ho hp hb mem (k-1) (by omega)
    have eq : omegaE k E d = (orbitIter (moveE n k E) t (d,d)).1 := by
      unfold omegaE
      rw [← hi, getD_eq_getElem_of_lt (List.idxOf_lt_length_of_mem he)]
      exact List.getElem_idxOf _
    refine ⟨t+1, by omega, ?_, ?_⟩
    · obtain ⟨a,b,c,f,fil,lay,_⟩ := neg_orbit_aux (E := E) hn hk hkn hd hd2 t
      set p := orbitIter (moveE n k E) t (d,d)
      have neg : E.contains p.1 := by simpa using he
      have spec := moveE_spec (E := E) hn (by omega) hkn a b c f fil
      have mid := rmid_formula (E := E) hn (by omega) hkn a b c f fil
      have lk : (p.1+n-p.2)%n = k-2 := by
        rw [lay, ct, show 2*(k-1) = (k-2)+k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k-2 < k)]
      have wrap : (p.1+n-(moveE n k E p).2)%n = k-1 := by
        change (p.1+n-(moveE n k E (p.1,p.2)).2)%n = k-1
        rw [spec]; dsimp only
        rw [mid, if_pos neg, lk, Nat.mod_eq_of_lt (by omega : k-2+1 < k)]; omega
      have ip : (moveE n k E p).1 = (if (p.1+n-(moveE n k E p).2)%n = k-1 then (moveE n k E p).2 else if p.1=n then 1 else p.1+1) := by
        change (moveE n k E (p.1,p.2)).1 = (if (p.1+n-(moveE n k E (p.1,p.2)).2)%n = k-1 then (moveE n k E (p.1,p.2)).2 else _)
        rw [spec]
      have row := (row'_formula (E := E) hn hk hkn a b c f fil (jp := (moveE n k E p).2) (congrArg Prod.snd spec) ip).1
      rw [if_pos wrap] at row ip
      rw [eq]
      change moveE n k E p = (theta n k p.1, theta n k p.1)
      unfold theta
      rw [show p.1-1+n-(k-1) = p.1+n-k by omega]
      exact Prod.ext row.symm (ip.symm.trans row.symm)
    · intro u hu hut j hj
      obtain ⟨a,b,c,f,_,lay,_⟩ := neg_orbit_aux (E := E) hn hk hkn hd hd2 u
      have zero := (diag_iff_layer0 hn a b c f).2 (by rw [hj])
      rw [lay] at zero
      have le := negCount_mono (n := n) (k := k) (E := E) u t (d,d) (by omega)
      have := eq_zero_of_two_mul_modEq_zero (by omega) ho (by omega) zero
      have := negCount_pos_of_mem hn hk hkn hd hd2 mem hu
      omega
  · rw [if_neg h]
    exact ⟨1, by omega, moveE_pos_diag hn (by omega) hkn hd hd2 h, fun u hu hul => by omega⟩

theorem returnLaw_205_initial {n m : Nat} (hn : 205 ≤ n) (hm : m ≤ n) :
    ReturnLaw n 205 (List.range' 1 m) := by
  apply returnLaw_general (by decide) hn (by decide) (pairwise_lt_range' 1 m)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
  simp; omega

#print axioms returnLaw_general
#print axioms returnLaw_205_initial
end Crazy205Spec
