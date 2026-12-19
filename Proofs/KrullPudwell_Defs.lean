import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-! # Krull–Pudwell：`n = 10` 时不存在 layered 的 1423-最优逆双表

Krull–Pudwell, "Packing patterns in symmetric words", Australas. J. Combin.
84(2) (2022) 238–257, p.250 猜想：对一切 `n`，存在 layered `π` 使 `ππ^r`
在 `R_n` 中 1423-最优。`n = 10` 的反例：`p_B = [1,8,7,6,5,4,3,9,2,10]` 给出
`occ1423 (p_B p_B^r) = 296`，而全部 512 个 layered 排列的最大值是 294。
-/

namespace KrullPudwell

/-- 反向双表 ππ^r。 -/
def rdl (p : List ℕ) : List ℕ := p ++ p.reverse

/-- w 中 1423 的出现次数：下标 i<j<k<l（取自 range 的长 4 子列，自动递增）且 w_i < w_k < w_l < w_j。 -/
def occ1423 (w : List ℕ) : ℕ :=
  ((List.range w.length).sublistsLen 4).countP fun q =>
    decide (w.getD (q.getD 0 0) 0 < w.getD (q.getD 2 0) 0 ∧
            w.getD (q.getD 2 0) 0 < w.getD (q.getD 3 0) 0 ∧
            w.getD (q.getD 3 0) 0 < w.getD (q.getD 1 0) 0)

/-- p 含模式 σ：有递增下标组 q（长度 |σ|）使 p 在 q 上的值与 σ 同序。 -/
def Contains (p σ : List ℕ) : Prop :=
  ∃ q ∈ (List.range p.length).sublistsLen σ.length,
    ∀ s < σ.length, ∀ t < σ.length,
      (σ.getD s 0 < σ.getD t 0 ↔ p.getD (q.getD s 0) 0 < p.getD (q.getD t 0) 0)

/-- layered：避开 231 与 312（原文 3.2 节的定义）。 -/
def Layered (p : List ℕ) : Prop := ¬ Contains p [2, 3, 1] ∧ ¬ Contains p [3, 1, 2]


/-- 扁平四元组计数：occ1423 条件的递增四元组全集。 -/
def occQuads (w : List ℕ) : List (List ℕ) :=
  (List.range w.length).flatMap fun a =>
  ((List.range w.length).filter (a < ·)).flatMap fun b =>
  ((List.range w.length).filter (b < ·)).flatMap fun c =>
  (((List.range w.length).filter (c < ·)).filter fun d =>
    decide (w.getD a 0 < w.getD c 0 ∧ w.getD c 0 < w.getD d 0 ∧
            w.getD d 0 < w.getD b 0)).map fun d => [a, b, c, d]


theorem mem_occQuads {w : List ℕ} {q : List ℕ} :
    q ∈ occQuads w ↔ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < w.length ∧
      q = [a, b, c, d] ∧
      (w.getD a 0 < w.getD c 0 ∧ w.getD c 0 < w.getD d 0 ∧ w.getD d 0 < w.getD b 0) := by
  simp only [occQuads, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    exact ⟨a, b, c, d, hb.2, hc.2, hd.1.2, hd.1.1, rfl, by simpa using hd.2⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, rfl, hcond⟩
    refine ⟨a, lt_trans hab (lt_trans hbc (lt_trans hcd hd)), b, ⟨lt_trans hbc (lt_trans hcd hd), hab⟩,
      c, ⟨lt_trans hcd hd, hbc⟩, d, ⟨⟨hd, hcd⟩, ?_⟩, rfl⟩
    simpa using hcond



theorem nodup_occQuads (w : List ℕ) : (occQuads w).Nodup := by
  unfold occQuads
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun c _ => ?_, ?_⟩
      · exact List.Nodup.map_on (fun x _ y _ hxy => by
          have h := congrArg (fun q : List ℕ => q.getD 3 0) hxy
          exact h) ((List.nodup_range.filter _).filter _)
      · refine List.Pairwise.imp (R := (· ≠ ·)) ?_
          ((List.nodup_range.filter _) : (List.filter (fun x => decide (b < x))
            (List.range w.length)).Nodup)
        intro c c' hcc'
        simp only [Function.onFun, List.disjoint_left]
        intro x hx hx'
        simp only [List.mem_map] at hx hx'
        obtain ⟨d, -, rfl⟩ := hx
        obtain ⟨d', -, hdd'⟩ := hx'
        exact hcc' ((congrArg (fun q : List ℕ => q.getD 2 0) hdd').symm)
    · refine List.Pairwise.imp (R := (· ≠ ·)) ?_
        ((List.nodup_range.filter _) : (List.filter (fun x => decide (a < x))
          (List.range w.length)).Nodup)
      intro b b' hbb'
      simp only [Function.onFun, List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_flatMap, List.mem_map] at hx hx'
      obtain ⟨c, -, d, -, rfl⟩ := hx
      obtain ⟨c', -, d', -, hdd'⟩ := hx'
      exact hbb' (congrArg (fun q : List ℕ => q.getD 1 0) hdd').symm
  · refine List.Pairwise.imp (R := (· ≠ ·)) ?_ List.nodup_range
    intro a a' haa'
    simp only [Function.onFun, List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_flatMap, List.mem_map] at hx hx'
    obtain ⟨b, -, c, -, d, -, rfl⟩ := hx
    obtain ⟨b', -, c', -, d', -, hdd'⟩ := hx'
    exact haa' (congrArg (fun q : List ℕ => q.getD 0 0) hdd').symm


theorem pairwise_lt_sublist {l₁ l₂ : List ℕ} (h : List.Sublist l₁ l₂)
    (hp : l₂.Pairwise (· < ·)) : l₁.Pairwise (· < ·) := by
  induction h with
  | slnil => exact List.Pairwise.nil
  | cons a _ ih => exact ih hp.tail
  | @cons_cons a l₁ l₂ hs ih =>
    rw [List.pairwise_cons] at hp ⊢
    exact ⟨fun x hx => hp.1 x (hs.subset hx), ih hp.2⟩

theorem sublist_range_iff {q : List ℕ} {n : ℕ} :
    List.Sublist q (List.range n) ↔ (∀ i j : ℕ, i < j → j < q.length → q.getD i 0 < q.getD j 0) ∧
      ∀ x ∈ q, x < n := by
  constructor
  · intro h
    have hpw : q.Pairwise (· < ·) := pairwise_lt_sublist h List.pairwise_lt_range
    refine ⟨fun i j hij hj => ?_, fun x hx => ?_⟩
    · have hi : i < q.length := by omega
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact (List.pairwise_iff_getElem.1 hpw) i j hi hj hij
    · have : x ∈ List.range n := h.subset hx
      exact List.mem_range.1 this
  · rintro ⟨hmono, hbdd⟩
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    refine ⟨OrderEmbedding.ofStrictMono
      (fun i => (⟨q.getD i 0, ?_⟩ : Fin (List.range n).length)) ?_, ?_⟩
    · simp only [List.length_range]
      have hi : (i : ℕ) < q.length := i.is_lt
      have hmem : q.getD (i : ℕ) 0 ∈ q := by
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      exact hbdd _ hmem
    · intro i j hij
      have h := hmono i j hij (by omega)
      exact h
    · intro i
      have hi : (i : ℕ) < q.length := i.is_lt
      have hlt : q.getD (i : ℕ) 0 < n := by
        have hmem : q.getD (i : ℕ) 0 ∈ q := by
          rw [List.getD_eq_getElem _ _ hi]
          exact List.getElem_mem hi
        exact hbdd _ hmem
      show q.get i = (List.range n).get _
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_range]
      exact (List.getD_eq_getElem _ _ hi).symm

theorem occ1423_eq (w : List ℕ) : occ1423 w = (occQuads w).length := by
  rw [occ1423, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  refine (List.perm_ext_iff_of_nodup ((List.nodup_sublistsLen 4 List.nodup_range).filter _)
    (nodup_occQuads w)).2 ?_
  intro q
  rw [List.mem_filter, mem_occQuads]
  constructor
  · rintro ⟨hq, hcond⟩
    rw [List.mem_sublistsLen] at hq
    obtain ⟨hsub, hlen⟩ := hq
    rw [sublist_range_iff] at hsub
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, q = [a, b, c, d] := by
      match q, hlen with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · have h := hsub.1 0 1 (by norm_num) (by simp [hlen])
      simpa using h
    · have h := hsub.1 1 2 (by norm_num) (by simp [hlen])
      simpa using h
    · have h := hsub.1 2 3 (by norm_num) (by simp [hlen])
      simpa using h
    · have hmem : d ∈ ([a, b, c, d] : List ℕ) := by simp
      have h := hsub.2 d hmem
      simpa using h
    · have h : (w.getD a 0 < w.getD c 0 ∧ w.getD c 0 < w.getD d 0 ∧
          w.getD d 0 < w.getD b 0) := by
        have h2 := hcond
        rw [decide_eq_true_eq] at h2
        simpa using h2
      exact h
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, rfl, hcond⟩
    refine ⟨?_, by simpa using hcond⟩
    rw [List.mem_sublistsLen]
    refine ⟨?_, rfl⟩
    rw [sublist_range_iff]
    refine ⟨fun i j hij hj => ?_, fun x hx => ?_⟩
    · have hj4 : j < 4 := by omega
      have hi4 : i < 4 := by omega
      have hget : ∀ k : ℕ, (hk : k < 4) → ([a, b, c, d] : List ℕ).getD k 0 =
          ([a, b, c, d] : List ℕ)[k]'(by simp [hk]) := by
        intro k hk
        exact List.getD_eq_getElem _ _ (by simp [hk])
      rw [hget i hi4, hget j hj4]
      interval_cases i <;> interval_cases j <;> simp_all <;> omega
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega


theorem getD_drop_of_lt {l : List ℕ} {d i : ℕ} (h : i < (l.drop d).length) :
    (l.drop d).getD i 0 = l.getD (d + i) 0 := by
  have h1 : d + i < l.length := by
    rw [List.length_drop] at h
    omega
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h1,
    List.getElem_drop]

theorem contains231_iff {p : List ℕ} :
    Contains p [2, 3, 1] ↔ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < p.length ∧
      p.getD k 0 < p.getD i 0 ∧ p.getD i 0 < p.getD j 0 := by
  constructor
  · rintro ⟨q, hq, hcond⟩
    rw [List.mem_sublistsLen] at hq
    obtain ⟨hsub, hlen⟩ := hq
    rw [sublist_range_iff] at hsub
    obtain ⟨i, j, k, rfl⟩ : ∃ i j k, q = [i, j, k] := by
      match q, hlen with
      | [i, j, k], _ => exact ⟨i, j, k, rfl⟩
    refine ⟨i, j, k, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hsub.1 0 1 (by norm_num) (by simp)
      simpa using h
    · have h := hsub.1 1 2 (by norm_num) (by simp)
      simpa using h
    · have hmem : k ∈ ([i, j, k] : List ℕ) := by simp
      have h := hsub.2 k hmem
      simpa using h
    · have h := (hcond 2 (by norm_num) 0 (by norm_num))
      simp only [List.getD] at h ⊢
      exact h.1 (by norm_num)
    · have h := (hcond 0 (by norm_num) 1 (by norm_num))
      simp only [List.getD] at h ⊢
      exact h.1 (by norm_num)
  · rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
    refine ⟨[i, j, k], ?_, fun s hs t ht => ?_⟩
    · rw [List.mem_sublistsLen]
      refine ⟨?_, rfl⟩
      rw [sublist_range_iff]
      refine ⟨fun a b hab hb => ?_, fun x hx => ?_⟩
      · have hb4 : b < 3 := by
          have : ([i, j, k] : List ℕ).length = 3 := by simp
          omega
        have ha3 : a < 3 := by omega
        have hget : ∀ t : ℕ, (ht : t < 3) → ([i, j, k] : List ℕ).getD t 0 =
            ([i, j, k] : List ℕ)[t]'(by simp [ht]) := by
          intro t ht
          exact List.getD_eq_getElem _ _ (by simp [ht])
        rw [hget a ha3, hget b hb4]
        interval_cases a <;> interval_cases b <;> simp_all <;> omega
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
    · have hs3 : s < 3 := hs
      have ht3 : t < 3 := ht
      have hg : ∀ u : ℕ, (hu : u < 3) → ([i, j, k] : List ℕ).getD u 0 =
          (match u, hu with | 0, _ => i | 1, _ => j | _, _ => k) := by
        intro u hu
        interval_cases u <;> simp
      have hσ : ∀ u : ℕ, (hu : u < 3) → ([2, 3, 1] : List ℕ).getD u 0 =
          (match u, hu with | 0, _ => 2 | 1, _ => 3 | _, _ => 1) := by
        intro u hu
        interval_cases u <;> simp
      rw [hσ s hs3, hσ t ht3, hg s hs3, hg t ht3]
      interval_cases s <;> interval_cases t <;> constructor <;> intro hlt <;> simp_all <;> omega

theorem contains312_iff {p : List ℕ} :
    Contains p [3, 1, 2] ↔ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < p.length ∧
      p.getD j 0 < p.getD k 0 ∧ p.getD k 0 < p.getD i 0 := by
  constructor
  · rintro ⟨q, hq, hcond⟩
    rw [List.mem_sublistsLen] at hq
    obtain ⟨hsub, hlen⟩ := hq
    rw [sublist_range_iff] at hsub
    obtain ⟨i, j, k, rfl⟩ : ∃ i j k, q = [i, j, k] := by
      match q, hlen with
      | [i, j, k], _ => exact ⟨i, j, k, rfl⟩
    refine ⟨i, j, k, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hsub.1 0 1 (by norm_num) (by simp)
      simpa using h
    · have h := hsub.1 1 2 (by norm_num) (by simp)
      simpa using h
    · have hmem : k ∈ ([i, j, k] : List ℕ) := by simp
      have h := hsub.2 k hmem
      simpa using h
    · have h := (hcond 1 (by norm_num) 2 (by norm_num))
      simp only [List.getD] at h ⊢
      exact h.1 (by norm_num)
    · have h := (hcond 2 (by norm_num) 0 (by norm_num))
      simp only [List.getD] at h ⊢
      exact h.1 (by norm_num)
  · rintro ⟨i, j, k, hij, hjk, hk, h1, h2⟩
    refine ⟨[i, j, k], ?_, fun s hs t ht => ?_⟩
    · rw [List.mem_sublistsLen]
      refine ⟨?_, rfl⟩
      rw [sublist_range_iff]
      refine ⟨fun a b hab hb => ?_, fun x hx => ?_⟩
      · have hb4 : b < 3 := by
          have : ([i, j, k] : List ℕ).length = 3 := by simp
          omega
        have ha3 : a < 3 := by omega
        have hget : ∀ t : ℕ, (ht : t < 3) → ([i, j, k] : List ℕ).getD t 0 =
            ([i, j, k] : List ℕ)[t]'(by simp [ht]) := by
          intro t ht
          exact List.getD_eq_getElem _ _ (by simp [ht])
        rw [hget a ha3, hget b hb4]
        interval_cases a <;> interval_cases b <;> simp_all <;> omega
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
    · have hs3 : s < 3 := hs
      have ht3 : t < 3 := ht
      have hg : ∀ u : ℕ, (hu : u < 3) → ([i, j, k] : List ℕ).getD u 0 =
          (match u, hu with | 0, _ => i | 1, _ => j | _, _ => k) := by
        intro u hu
        interval_cases u <;> simp
      have hσ : ∀ u : ℕ, (hu : u < 3) → ([3, 1, 2] : List ℕ).getD u 0 =
          (match u, hu with | 0, _ => 3 | 1, _ => 1 | _, _ => 2) := by
        intro u hu
        interval_cases u <;> simp
      rw [hσ s hs3, hσ t ht3, hg s hs3, hg t ht3]
      interval_cases s <;> interval_cases t <;> constructor <;> intro hlt <;> simp_all <;> omega


def wordsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | fuel + 1, _, 0 => [[]]
  | fuel + 1, s, n + 1 =>
      (List.range' 1 (n + 1)).flatMap fun c =>
        (wordsAux fuel (s + c) (n + 1 - c)).map
          (List.append (List.range' s c).reverse)

theorem wordsAux_stable : ∀ (n f g s : ℕ), n < f → n < g →
    wordsAux f s n = wordsAux g s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro f g s hf hg
    match n, f, g with
    | 0, f, g => cases f <;> cases g <;> rfl
    | n + 1, f + 1, g + 1 =>
      have h1 : n < f := by omega
      have h2 : n < g := by omega
      simp only [wordsAux]
      apply List.flatMap_congr
      intro c hc
      rw [List.mem_range'] at hc
      obtain ⟨t, ht, rfl⟩ := hc
      have hlt : n + 1 - (1 + 1 * t) < n + 1 := by omega
      have heq := IH (n + 1 - (1 + 1 * t)) hlt f g (s + (1 + 1 * t)) (by omega) (by omega)
      rw [heq]
    | _, 0, _ + 1 => omega
    | _, _ + 1, 0 => omega

theorem eq_of_perm_pairwise_gt {l₁ l₂ : List ℕ} (hperm : List.Perm l₁ l₂)
    (h₁ : l₁.Pairwise (· > ·)) (h₂ : l₂.Pairwise (· > ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    have : l₂ = [] := List.Perm.eq_nil hperm.symm
    simp [this]
  | cons a r₁ ih =>
    obtain ⟨b, r₂, rfl⟩ : ∃ b r₂, l₂ = b :: r₂ := by
      match l₂ with
      | [] => exact absurd hperm (by simp)
      | b :: r₂ => exact ⟨b, r₂, rfl⟩
    have hab : a = b := by
      by_contra hne
      have ha_mem : a ∈ b :: r₂ := hperm.subset (by simp)
      have hb_mem : b ∈ a :: r₁ := hperm.symm.subset (by simp)
      rw [List.pairwise_cons] at h₁ h₂
      rcases (List.mem_cons.1 ha_mem) with rfl | ha'
      · exact hne rfl
      · have hba : b > a := h₂.1 a ha'
        have hab2 : a > b := h₁.1 b (by
          rcases (List.mem_cons.1 hb_mem) with rfl | hb'
          · exact absurd rfl hne
          · exact hb')
        omega
    subst hab
    have hperm' : List.Perm r₁ r₂ := List.Perm.cons_inv hperm
    rw [ih hperm' h₁.tail h₂.tail]


theorem range'_filter_le_length : ∀ (n s C : ℕ),
    ((List.range' s n).filter (fun x => decide (x ≤ C))).length = min n (C + 1 - s)
  | 0, _, _ => by simp
  | n + 1, s, C => by
    rw [List.range'_succ, List.filter_cons]
    by_cases h : s ≤ C
    · have hd : (decide (s ≤ C)) = true := by simp [h]
      rw [if_pos hd]
      simp only [List.length_cons]
      rw [range'_filter_le_length n (s + 1) C]
      omega
    · have hd : ¬ ((decide (s ≤ C)) = true) := by simp [h]
      rw [if_neg hd, range'_filter_le_length n (s + 1) C]
      omega

def layeredFrom (s n : Nat) : List (List Nat) := wordsAux (n + 1) s n

theorem layeredFrom_succ (s n : Nat) : layeredFrom s (n + 1) =
    (List.range' 1 (n + 1)).flatMap fun c =>
      (layeredFrom (s + c) (n + 1 - c)).map (List.append (List.range' s c).reverse) := by
  unfold layeredFrom
  rw [wordsAux]
  apply List.flatMap_congr
  intro c hc
  obtain ⟨t, ht, rfl⟩ := List.mem_range'.mp hc
  rw [wordsAux_stable _ (n + 1) (n + 1 - (1 + 1 * t) + 1) _ (by omega) (by omega)]

def layeredWords (n : Nat) := layeredFrom 1 n

set_option maxHeartbeats 2000000 in
theorem layeredWords_length : (layeredWords 10).length = 512 := by decide +kernel

#print axioms layeredWords_length
#print axioms layeredFrom_succ
#print axioms occ1423_eq
#print axioms contains231_iff
#print axioms contains312_iff

end KrullPudwell
