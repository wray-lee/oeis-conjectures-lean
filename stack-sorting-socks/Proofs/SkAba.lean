import Papers.arxiv_2408_05377.PreimagesFertility
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Preimages under the classical `aba` stack-sorting map

`F q` is the number of words mapped to `q` and `g k w` is the sum, over all ways to cut `w` into
`k` possibly empty factors, of the products of the values of `F`. For `x ∉ w` and `k ≥ 1` we have
`F (w x^k) = g k w`. If `c` is a sorted word whose letters do not occur in `w`, then `F (w c)` is
a combination of the numbers `g 1 w, g 2 w, …` with nonnegative coefficients that depend only
on `c`.
-/

namespace SockA

open Papers.arxiv_2408_05377 Finset

/-! ### Structure of the map

The first four lemmas are copied from the private lemmas of
`Papers.arxiv_2408_05377.PreimagesFertility` (google-deepmind/formal-papers-2024). -/

theorem exists_split {m : ℕ} {xs : List ℕ} (hm : m ∈ xs) :
    ∃ s rest : List ℕ, m ∉ s ∧ xs = s ++ m :: rest := by
  induction xs with
  | nil => cases hm
  | cons a as ih =>
    by_cases ham : a = m
    · subst ham
      exact ⟨[], as, by simp, rfl⟩
    · obtain ⟨s, rest, hms, rfl⟩ := ih ((List.mem_cons.1 hm).resolve_left (Ne.symm ham))
      refine ⟨a :: s, rest, fun h ↦ ?_, rfl⟩
      rcases List.mem_cons.1 h with rfl | hs
      · exact ham rfl
      · exact hms hs

theorem split_unique {m : ℕ} {s₁ r₁ s₂ r₂ : List ℕ} (h₁ : m ∉ s₁) (h₂ : m ∉ s₂)
    (heq : s₁ ++ m :: r₁ = s₂ ++ m :: r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => simpa using heq
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (h₂ (heq.1 ▸ List.mem_cons_self))
  | cons a as ih =>
    cases s₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact False.elim (h₁ (heq.1.symm ▸ List.mem_cons_self))
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, heq'⟩ := heq
      have := ih (fun h ↦ h₁ (List.mem_cons_of_mem _ h))
        (fun h ↦ h₂ (List.mem_cons_of_mem _ h)) heq'
      exact ⟨congrArg (a :: ·) this.1, this.2⟩

theorem decompose (x : ℕ) (rest : List ℕ) :
    ∃ (l₁ : ℕ) (blocks : List (List ℕ × ℕ)) (sLast : List ℕ),
      0 < l₁ ∧ x ∉ sLast ∧ (∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2) ∧
      x :: rest = List.replicate l₁ x ++
        blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast := by
  have haux : ∀ n : ℕ, ∀ rest : List ℕ, rest.length = n →
      ∃ (l₁ : ℕ) (blocks : List (List ℕ × ℕ)) (sLast : List ℕ),
        0 < l₁ ∧ x ∉ sLast ∧ (∀ b ∈ blocks, x ∉ b.1 ∧ 0 < b.2) ∧
        x :: rest = List.replicate l₁ x ++
          blocks.foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast := by
    intro n
    refine Nat.strong_induction_on n fun n ih rest hn ↦ ?_
    by_cases hx : x ∈ rest
    · obtain ⟨s₀, rest', hs₀, rfl⟩ := exists_split hx
      obtain ⟨l₁, blocks, sLast, hl₁, hsLast, hblocks, heq⟩ :=
        ih rest'.length (by simp [← hn]; omega) rest' rfl
      refine ⟨1, (s₀, l₁) :: blocks, sLast, Nat.zero_lt_one, hsLast, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact ⟨hs₀, hl₁⟩
        · exact hblocks b hb'
      · simp only [List.replicate_one, List.foldr_cons, List.singleton_append]
        rw [List.append_assoc, ← heq]
    · exact ⟨1, [], rest, Nat.zero_lt_one, hx, by simp, by simp⟩
  exact haux rest.length rest rfl

/-- First-block recurrence for `phiAba`. -/
theorem phiAba_split (x : ℕ) {s : List ℕ} (hs : x ∉ s) (rest : List ℕ) :
    phiAba (x :: (s ++ x :: rest)) = phiAba s ++ phiAba (x :: rest) ++ [x] := by
  obtain ⟨l₁, blocks, sLast, hl₁, hsLast, hblocks, heq⟩ := decompose x rest
  have hb' : ∀ b ∈ (s, l₁) :: blocks, x ∉ b.1 ∧ 0 < b.2 := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact ⟨hs, hl₁⟩
    · exact hblocks b hb'
  have h1 := phiAba_block_split_tail x l₁ hl₁ blocks sLast hsLast hblocks
  have h2 := phiAba_block_split_tail x 1 Nat.zero_lt_one ((s, l₁) :: blocks) sLast hsLast hb'
  dsimp only at h1 h2
  have hlhs : x :: (s ++ x :: rest) = List.replicate 1 x ++
      ((s, l₁) :: blocks).foldr (fun b acc ↦ b.1 ++ List.replicate b.2 x ++ acc) sLast := by
    simp only [List.replicate_one, List.foldr_cons, List.singleton_append]
    rw [List.append_assoc, ← heq]
  rw [hlhs, h2, heq, h1]
  simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.append_assoc]
  rw [show 1 + (l₁ + (blocks.map Prod.snd).sum) = l₁ + (blocks.map Prod.snd).sum + 1 by omega,
    List.replicate_succ']

theorem phiAba_cons_free {x : ℕ} {u : List ℕ} (hx : x ∉ u) :
    phiAba (x :: u) = phiAba u ++ [x] := by
  simpa using phiAba_single_block x 1 Nat.zero_lt_one u hx 0

/-- The last output letter is the first input letter. -/
theorem phiAba_last (x : ℕ) (xs : List ℕ) : ∃ v : List ℕ, phiAba (x :: xs) = v ++ [x] := by
  by_cases hx : x ∈ xs
  · obtain ⟨s, rest, hs, rfl⟩ := exists_split hx
    exact ⟨phiAba s ++ phiAba (x :: rest), phiAba_split x hs rest⟩
  · exact ⟨phiAba xs, phiAba_cons_free hx⟩

theorem starts {x : ℕ} {t v : List ℕ} (h : phiAba t = v ++ [x]) : ∃ t', t = x :: t' := by
  rcases t with _ | ⟨y, t⟩
  · simp at h
  · obtain ⟨u, hu⟩ := phiAba_last y t
    rw [hu] at h
    have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact ⟨t, by rw [this]⟩

theorem mem_phiAba {x : ℕ} {s : List ℕ} : x ∈ phiAba s ↔ x ∈ s := (phiAba_perm s).mem_iff

/-! ### The counting functions -/

/-- The words mapped to `q`. -/
def Fb (q : List ℕ) : Finset (List ℕ) := q.permutations.toFinset.filter fun w ↦ phiAba w = q

/-- The number of words mapped to `q`. -/
def F (q : List ℕ) : ℕ := (Fb q).card

theorem mem_Fb {q w : List ℕ} : w ∈ Fb q ↔ phiAba w = q := by
  rw [Fb, mem_filter, List.mem_toFinset, List.mem_permutations]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (phiAba_perm w).symm, h⟩⟩

theorem F_nil : F [] = 1 := by
  rw [F, card_eq_one]
  refine ⟨[], ?_⟩
  ext w
  rw [mem_Fb, mem_singleton]
  constructor
  · intro h
    have := (phiAba_perm w).length_eq
    rw [h] at this
    exact List.length_eq_zero_iff.1 this.symm
  · rintro rfl; exact phiAba_nil

/-- The weighted number of ways to cut `w` into `k` factors. -/
def g : ℕ → List ℕ → ℕ
  | 0, w => if w = [] then 1 else 0
  | k + 1, w => ∑ i ∈ range (w.length + 1), F (w.take i) * g k (w.drop i)

theorem g_one (w : List ℕ) : g 1 w = F w := by
  rw [g, sum_range_succ, sum_eq_zero]
  · simp [g]
  · intro i hi
    have hi' := mem_range.1 hi
    have : w.drop i ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
    rw [g, ite_eq_right this, Nat.mul_zero]

theorem F_single {x : ℕ} {w : List ℕ} (hx : x ∉ w) : F (w ++ [x]) = F w := by
  symm
  refine card_bij (fun u _ ↦ x :: u) (fun u hu ↦ ?_) (fun u _ v _ h ↦ List.cons_injective h)
    (fun p hp ↦ ?_)
  · rw [mem_Fb] at hu ⊢
    rw [phiAba_cons_free (by rw [← mem_phiAba, hu]; exact hx), hu]
  · rw [mem_Fb] at hp
    obtain ⟨u, rfl⟩ := starts hp
    have hxu : x ∉ u := by
      have h1 := (phiAba_perm (x :: u)).count_eq x
      rw [hp, List.count_append, List.count_eq_zero.2 hx, List.count_cons_self] at h1
      rw [← List.count_eq_zero]
      simp at h1
      omega
    rw [phiAba_cons_free hxu] at hp
    exact ⟨u, mem_Fb.2 (List.append_inj_left' hp rfl), rfl⟩

theorem F_rec {x : ℕ} {w : List ℕ} (hx : x ∉ w) (k : ℕ) :
    F (w ++ List.replicate (k + 2) x) =
      ∑ i ∈ range (w.length + 1), F (w.take i) * F (w.drop i ++ List.replicate (k + 1) x) := by
  symm
  simp only [F, ← card_product]
  rw [← card_sigma]
  refine card_bij (fun p _ ↦ x :: (p.2.1 ++ p.2.2)) ?_ ?_ ?_
  · rintro ⟨i, s, t⟩ h
    simp only [mem_sigma, mem_product, mem_Fb] at h
    obtain ⟨-, hs, ht⟩ := h
    rw [mem_Fb]
    have ht' := ht
    rw [List.replicate_succ', ← List.append_assoc] at ht'
    obtain ⟨t', rfl⟩ := starts ht'
    have hxs : x ∉ s := by
      rw [← mem_phiAba, hs]; exact fun h ↦ hx (List.mem_of_mem_take h)
    dsimp only
    rw [phiAba_split x hxs, hs, ht, ← List.append_assoc, List.take_append_drop,
      List.append_assoc, ← List.replicate_succ']
  · rintro ⟨i, s, t⟩ h ⟨i', s', t'⟩ h' heq
    simp only [mem_sigma, mem_product, mem_Fb, mem_range] at h h'
    obtain ⟨hi, hs, ht⟩ := h
    obtain ⟨hi', hs', ht'⟩ := h'
    have hxs : x ∉ s := by
      rw [← mem_phiAba, hs]; exact fun h ↦ hx (List.mem_of_mem_take h)
    have hxs' : x ∉ s' := by
      rw [← mem_phiAba, hs']; exact fun h ↦ hx (List.mem_of_mem_take h)
    rw [List.replicate_succ', ← List.append_assoc] at ht ht'
    obtain ⟨t, rfl⟩ := starts ht
    obtain ⟨t', rfl⟩ := starts ht'
    obtain ⟨rfl, rfl⟩ := split_unique hxs hxs' (List.cons_injective heq)
    have h1 := congrArg List.length (hs.symm.trans hs')
    simp only [List.length_take] at h1
    obtain rfl : i = i' := by omega
    rfl
  · intro p hp
    rw [mem_Fb] at hp
    have hp' := hp
    rw [List.replicate_succ', ← List.append_assoc] at hp'
    obtain ⟨r, rfl⟩ := starts hp'
    have hxr : x ∈ r := by
      have h1 := (phiAba_perm (x :: r)).count_eq x
      rw [hp, List.count_append, List.count_eq_zero.2 hx, List.count_cons_self,
        List.count_replicate_self] at h1
      exact List.count_pos_iff.1 (by omega)
    obtain ⟨s, rest, hs, rfl⟩ := exists_split hxr
    rw [phiAba_split x hs] at hp'
    have h1 := List.append_inj_left' hp' rfl
    obtain ⟨b, hb1, hb2⟩ : ∃ b, w = phiAba s ++ b ∧
        phiAba (x :: rest) = b ++ List.replicate (k + 1) x := by
      rcases List.append_eq_append_iff.1 h1 with ⟨b, h2, h3⟩ | ⟨b, h2, h3⟩
      · exact ⟨b, h2, h3⟩
      · have hb : b = [] := by
          rcases b with _ | ⟨y, b⟩
          · rfl
          · have hy : y = x := List.eq_of_mem_replicate (h3 ▸ (by simp : y ∈ y :: b ++ _))
            exact absurd (mem_phiAba.1 (by rw [h2, hy]; simp)) hs
        subst hb
        exact ⟨[], by simpa using h2.symm, by simpa using h3.symm⟩
    refine ⟨⟨(phiAba s).length, s, x :: rest⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_product, mem_Fb, mem_range]
    refine ⟨by rw [hb1, List.length_append]; omega, ?_, ?_⟩
    · rw [hb1, List.take_left]
    · rw [hb1, List.drop_left, hb2]

/-- The recursion for a last run of length `k + 1`. -/
theorem F_run (k : ℕ) : ∀ {x : ℕ} {w : List ℕ}, x ∉ w →
    F (w ++ List.replicate (k + 1) x) = g (k + 1) w := by
  induction k with
  | zero => intro x w hx; rw [g_one]; exact F_single hx
  | succ k ih =>
    intro x w hx
    rw [F_rec hx, g]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ih fun h ↦ hx (List.mem_of_mem_drop h)]

/-- The weighted number of ways to cut `w` into `m` nonempty factors. -/
def h : ℕ → List ℕ → ℕ
  | 0, w => if w = [] then 1 else 0
  | m + 1, w => ∑ i ∈ range w.length, F (w.take (i + 1)) * h m (w.drop (i + 1))

theorem h_zero (m : ℕ) : ∀ w : List ℕ, w.length < m → h m w = 0 := by
  induction m with
  | zero => intro w hw; simp at hw
  | succ m ih =>
    intro w hw
    rw [h]
    refine sum_eq_zero fun i hi ↦ ?_
    rw [ih _ (by have := mem_range.1 hi; rw [List.length_drop]; omega), Nat.mul_zero]

theorem g_eq (k : ℕ) : ∀ w : List ℕ, g k w = ∑ m ∈ range (k + 1), k.choose m * h m w := by
  induction k with
  | zero => intro w; simp [g, h]
  | succ k ih =>
    intro w
    have h1 : ∑ i ∈ range w.length, F (w.take (i + 1)) * g k (w.drop (i + 1)) =
        ∑ m ∈ range (k + 1), k.choose m * h (m + 1) w := by
      simp only [ih, h, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun m _ ↦ sum_congr rfl fun i _ ↦ by ring
    have h2 : g k w = ∑ m ∈ range (k + 1), k.choose (m + 1) * h (m + 1) w + h 0 w := by
      rw [ih w, sum_range_succ' _ k, sum_range_succ _ k]
      simp
    rw [g, sum_range_succ', h1, List.take_zero, List.drop_zero, F_nil, h2,
      sum_range_succ' _ (k + 1)]
    simp only [Nat.choose_succ_succ', Nat.choose_zero_right, add_mul, sum_add_distrib]
    ring

theorem g_lt {A B : List ℕ} (hle : ∀ m, h m A ≤ h m B) (hlt : h 1 A < h 1 B) (k : ℕ) :
    g (k + 1) A < g (k + 1) B := by
  rw [g_eq, g_eq]
  refine sum_lt_sum (fun m _ ↦ Nat.mul_le_mul_left _ (hle m)) ⟨1, by simp, ?_⟩
  rw [Nat.choose_one_right]
  exact Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos k)

/-! ### Nonnegative combinations -/

/-- On words with letters below `M`, the function is a nonnegative combination of
`g 1, g 2, …`. -/
inductive Rep (M : ℕ) : (List ℕ → ℕ) → Prop
  | base (k : ℕ) : Rep M (g (k + 1))
  | zero : Rep M fun _ ↦ 0
  | add {u v : List ℕ → ℕ} : Rep M u → Rep M v → Rep M fun w ↦ u w + v w
  | smul (c : ℕ) {u : List ℕ → ℕ} : Rep M u → Rep M fun w ↦ c * u w
  | congr {u v : List ℕ → ℕ} : Rep M u → (∀ w, (∀ x ∈ w, x < M) → u w = v w) → Rep M v

theorem Rep.sum {M : ℕ} {u : ℕ → List ℕ → ℕ} (n : ℕ) (hu : ∀ i < n, Rep M (u i)) :
    Rep M fun w ↦ ∑ i ∈ range n, u i w := by
  induction n with
  | zero => exact Rep.zero.congr fun w _ ↦ by simp
  | succ n ih =>
    exact ((ih fun i hi ↦ hu i (by omega)).add (hu n (by omega))).congr fun w _ ↦ by
      rw [sum_range_succ]

theorem Rep.conv {M : ℕ} {u : List ℕ → ℕ} (hu : Rep M u) :
    Rep M fun w ↦ ∑ i ∈ range (w.length + 1), F (w.take i) * u (w.drop i) := by
  induction hu with
  | base k => exact (Rep.base (k + 1)).congr fun w _ ↦ by rw [g]
  | zero => exact Rep.zero.congr fun w _ ↦ by simp
  | add _ _ h1 h2 => exact (h1.add h2).congr fun w _ ↦ by simp only [mul_add, sum_add_distrib]
  | smul c _ h1 =>
    exact (h1.smul c).congr fun w _ ↦ by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  | congr _ h1 h2 =>
    exact h2.congr fun w hw ↦ sum_congr rfl fun i _ ↦ by
      rw [h1 _ fun x hx ↦ hw x (List.mem_of_mem_drop hx)]

theorem Rep.lt {M : ℕ} {u : List ℕ → ℕ} (hu : Rep M u) {A B : List ℕ} (hA : ∀ x ∈ A, x < M)
    (hB : ∀ x ∈ B, x < M) (hg : ∀ k, g (k + 1) A < g (k + 1) B) :
    (∀ w, (∀ x ∈ w, x < M) → u w = 0) ∨ u A < u B := by
  induction hu with
  | base k => exact Or.inr (hg k)
  | zero => exact Or.inl fun _ _ ↦ rfl
  | add _ _ h1 h2 =>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl fun w hw ↦ by simp only [h1 w hw, h2 w hw]
    · right; simp only [h1 A hA, h1 B hB]; omega
    · right; simp only [h2 A hA, h2 B hB]; omega
    · right; dsimp only; omega
  | smul c _ h1 =>
    rcases h1 with h1 | h1
    · exact Or.inl fun w hw ↦ by simp only [h1 w hw, Nat.mul_zero]
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact Or.inl fun w _ ↦ Nat.zero_mul _
      · exact Or.inr (Nat.mul_lt_mul_of_pos_left h1 hc)
  | congr _ h1 h2 =>
    rcases h2 with h2 | h2
    · exact Or.inl fun w hw ↦ by rw [← h1 w hw, h2 w hw]
    · right; rwa [← h1 A hA, ← h1 B hB]

/-- Sorted words with letters from `M` on. -/
inductive Blk (M : ℕ) : List ℕ → Prop
  | nil : Blk M []
  | snoc {c : List ℕ} {x : ℕ} (k : ℕ) : Blk M c → x ∉ c → M ≤ x →
      Blk M (c ++ List.replicate (k + 1) x)

theorem Blk.take {M : ℕ} {c : List ℕ} (hc : Blk M c) : ∀ j, Blk M (c.take j) := by
  induction hc with
  | nil => intro j; simpa using Blk.nil
  | @snoc c x k h1 h2 h3 ih =>
    intro j
    rw [List.take_append]
    rcases Nat.lt_or_ge c.length j with hj | hj
    · rw [List.take_of_length_le hj.le, List.take_replicate]
      obtain ⟨i, hi⟩ : ∃ i, min (j - c.length) (k + 1) = i + 1 :=
        ⟨min (j - c.length) (k + 1) - 1, by omega⟩
      rw [hi]
      exact h1.snoc i h2 h3
    · rw [Nat.sub_eq_zero_of_le hj, List.take_zero, List.append_nil]
      exact ih j

/-- Appending a fixed sorted word with new letters gives nonnegative combinations. -/
theorem rep_append {M : ℕ} (L : ℕ) : ∀ c : List ℕ, c.length ≤ L → Blk M c → ∀ m,
    Rep M fun w ↦ g (m + 1) (w ++ c) := by
  induction L with
  | zero =>
    intro c hL _ m
    obtain rfl : c = [] := List.length_eq_zero_iff.1 (by omega)
    exact (Rep.base m).congr fun w _ ↦ by rw [List.append_nil]
  | succ L ih =>
    intro c hL hc
    have h0 : Rep M fun w ↦ F (w ++ c) := by
      cases hc with
      | nil => exact (Rep.base 0).congr fun w _ ↦ by rw [List.append_nil, g_one]
      | @snoc c x k h1 h2 h3 =>
        refine (ih c (by simp at hL; omega) h1 k).congr fun w hw ↦ ?_
        rw [← List.append_assoc, F_run k]
        intro hx
        rcases List.mem_append.1 hx with hx | hx
        · exact absurd (hw x hx) (by omega)
        · exact h2 hx
    intro m
    induction m with
    | zero => exact h0.congr fun w _ ↦ (g_one _).symm
    | succ m ihm =>
      refine (ihm.conv.add (Rep.sum (u := fun j w ↦ g (m + 1) (c.drop (j + 1)) *
        F (w ++ c.take (j + 1))) c.length fun j hj ↦ Rep.smul _ ?_)).congr fun w _ ↦ ?_
      · rcases Nat.lt_or_ge (j + 1) c.length with hj' | hj'
        · exact (ih (c.take (j + 1)) (by rw [List.length_take]; omega) (hc.take _) 0).congr
            fun w _ ↦ g_one _
        · rw [List.take_of_length_le hj']; exact h0
      · rw [g, List.length_append, Nat.add_right_comm, sum_range_add _ (w.length + 1)]
        congr 1
        · refine sum_congr rfl fun i hi ↦ ?_
          have hi' : i ≤ w.length := Nat.lt_succ_iff.1 (mem_range.1 hi)
          rw [List.take_append_of_le_length hi', List.drop_append_of_le_length hi']
        · refine sum_congr rfl fun j _ ↦ ?_
          have h1 : w.take (w.length + 1 + j) = w := List.take_of_length_le (by omega)
          have h2 : w.drop (w.length + 1 + j) = [] := List.drop_of_length_le (by omega)
          rw [List.take_append, List.drop_append, h1, h2, List.nil_append,
            show w.length + 1 + j - w.length = j + 1 by omega, Nat.mul_comm]

theorem g_nil (k : ℕ) : g k [] = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [g, F_nil, ih]

theorem F_pos {M : ℕ} {c : List ℕ} (hc : Blk M c) : 0 < F c := by
  induction hc with
  | nil => rw [F_nil]; exact Nat.zero_lt_one
  | @snoc c x k _ h2 _ ih =>
    rw [F_run k h2, g, sum_range_succ, List.take_length, List.drop_length, g_nil]
    omega

/-- The comparison principle. -/
theorem F_append_lt {M : ℕ} {A B c : List ℕ} (hA : ∀ x ∈ A, x < M) (hB : ∀ x ∈ B, x < M)
    (hc : Blk M c) (hle : ∀ m, h m A ≤ h m B) (hlt : h 1 A < h 1 B) :
    F (A ++ c) < F (B ++ c) := by
  have h1 := rep_append c.length c le_rfl hc 0
  rcases h1.lt hA hB (g_lt hle hlt) with h2 | h2
  · have := h2 [] (by simp)
    rw [g_one, List.nil_append] at this
    exact absurd this (F_pos hc).ne'
  · rwa [g_one, g_one] at h2

/-! ### Certified evaluation -/

/-- A factor of `w`. -/
def seg (w : List ℕ) (i p : ℕ) : List ℕ := (w.take p).drop i

theorem lsum (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem length_seg {w : List ℕ} {i p : ℕ} (hp : p ≤ w.length) : (seg w i p).length = p - i := by
  rw [seg, List.length_drop, List.length_take, Nat.min_eq_left hp]

theorem seg_nil_iff {w : List ℕ} {i p : ℕ} (hi : i ≤ p) (hp : p ≤ w.length) :
    seg w i p = [] ↔ i = p := by
  rw [← List.length_eq_zero_iff, length_seg hp]; omega

theorem take_seg {w : List ℕ} {i p j : ℕ} (hj : i + j ≤ p) :
    (seg w i p).take j = seg w i (i + j) := by
  rw [seg, seg, List.take_drop, List.take_take, Nat.min_eq_left hj]

theorem drop_seg {w : List ℕ} {i p j : ℕ} : (seg w i p).drop j = seg w (i + j) p := by
  rw [seg, seg, List.drop_drop]

/-- The table satisfies the recursion at the factor from `i` to `p + 1`. -/
def okAt (T : ℕ → ℕ → ℕ) (w : List ℕ) (i p : ℕ) : Prop :=
  let x := w.getD p 0
  let k := (seg w i (p + 1)).count x
  1 ≤ k ∧ k ≤ p + 1 - i ∧ seg w i (p + 1) = seg w i (p + 1 - k) ++ List.replicate k x ∧
    x ∉ seg w i (p + 1 - k) ∧
    T i (p + 1) = if k = 1 then T i p else
      ((List.range (p + 1 - k - i + 1)).map fun j ↦ T i (i + j) * T (i + j) p).sum

instance (T : ℕ → ℕ → ℕ) (w : List ℕ) (i p : ℕ) : Decidable (okAt T w i p) := by
  unfold okAt; infer_instance

theorem table_ok {T : ℕ → ℕ → ℕ} {w : List ℕ} (h0 : ∀ p < w.length + 1, T p p = 1)
    (h1 : ∀ p < w.length, ∀ i < p + 1, okAt T w i p) :
    ∀ d i p, p - i ≤ d → i ≤ p → p ≤ w.length → T i p = F (seg w i p) := by
  intro d
  induction d with
  | zero =>
    intro i p hd hi hp
    obtain rfl : i = p := by omega
    rw [h0 i (by omega), (seg_nil_iff le_rfl hp).2 rfl, F_nil]
  | succ d ih =>
    intro i p hd hi hp
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · rw [h0 i (by omega), (seg_nil_iff le_rfl hp).2 rfl, F_nil]
    · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      obtain ⟨h2, h3, h4, h5, h6⟩ := h1 p (by omega) i (by omega)
      generalize (seg w i (p + 1)).count (w.getD p 0) = k at *
      rw [h4, h6]
      rcases k with _ | _ | k
      · omega
      · rw [ite_eq_left rfl]
        simp only [Nat.zero_add, Nat.add_sub_cancel] at h5 ⊢
        rw [ih i p (by omega) (by omega) (by omega), List.replicate_one, F_single h5]
      · rw [ite_eq_right (by omega), lsum, F_rec h5, length_seg (by omega)]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj' := mem_range.1 hj
        rw [take_seg (by omega), ih i (i + j) (by omega) (by omega) (by omega),
          ih (i + j) p (by omega) (by omega) (by omega)]
        congr 2
        have h7 : seg w i p = seg w i (p + 1 - (k + 1 + 1)) ++
            List.replicate (k + 1) (w.getD p 0) := by
          have h8 := take_seg (w := w) (i := i) (p := p + 1) (j := p - i) (by omega)
          rw [show i + (p - i) = p by omega] at h8
          rw [← h8, h4, List.take_append, length_seg (by omega),
            List.take_of_length_le (by rw [length_seg (by omega)]; omega), List.take_replicate,
            show min (p - i - (p + 1 - (k + 1 + 1) - i)) (k + 1 + 1) = k + 1 by omega]
        rw [← drop_seg, h7, List.drop_append_of_le_length (by rw [length_seg (by omega)]; omega)]

/-- The rows of the second table are the numbers `h m` on the suffixes. -/
def hOk (T H : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i < n + 1, H 0 i = if i = n then 1 else 0) ∧
    ∀ m < n, ∀ i < n + 1, H (m + 1) i =
      ((List.range (n - i)).map fun j ↦ T i (i + (j + 1)) * H m (i + (j + 1))).sum

instance (T H : ℕ → ℕ → ℕ) (n : ℕ) : Decidable (hOk T H n) := by
  unfold hOk; infer_instance

theorem hOk_eq {T H : ℕ → ℕ → ℕ} {w : List ℕ} (hH : hOk T H w.length)
    (hT : ∀ i p, i ≤ p → p ≤ w.length → T i p = F (seg w i p)) (m : ℕ) (hm : m ≤ w.length) :
    ∀ i, i ≤ w.length → H m i = h m (seg w i w.length) := by
  induction m with
  | zero =>
    intro i hi; rw [hH.1 i (by omega), h]; simp only [seg_nil_iff hi le_rfl]
  | succ m ih =>
    intro i hi
    rw [hH.2 m (by omega) i (by omega), h, lsum, length_seg le_rfl]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    rw [take_seg (by omega), drop_seg, hT i _ (by omega) (by omega),
      ih (by omega) _ (by omega)]

/-- Table lookup. -/
def look (l : List (List ℕ)) (i p : ℕ) : ℕ := (l.getD i []).getD p 0

/-- The word `1 2² 3³ 4⁴ 5⁵`. -/
def wA : List ℕ := [0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4]

/-- The word `1 2² 3² 4³ 5³ 6⁴`. -/
def wB : List ℕ := [0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5]

/-- Values of `F` on the factors of `wA`. -/
def tA : List (List ℕ) :=
  [[1, 1, 1, 2, 2, 6, 13, 13, 45, 114, 250, 250, 922, 2508, 5964, 13068],
    [0, 1, 1, 1, 1, 3, 6, 6, 20, 49, 104, 104, 380, 1022, 2399, 5182],
    [0, 0, 1, 1, 1, 2, 3, 3, 10, 24, 49, 49, 176, 465, 1072, 2273],
    [0, 0, 0, 1, 1, 1, 1, 1, 4, 10, 20, 20, 70, 181, 410, 856],
    [0, 0, 0, 0, 1, 1, 1, 1, 3, 6, 10, 10, 35, 90, 201, 410],
    [0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 4, 4, 15, 40, 90, 181],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 5, 15, 35, 70],
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 4, 10, 20, 35],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 3, 6, 10, 15],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 4, 5],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Values of `F` on the factors of `wB`. -/
def tB : List (List ℕ) :=
  [[1, 1, 1, 2, 2, 6, 6, 21, 53, 53, 194, 522, 522, 1989, 5613, 13838],
    [0, 1, 1, 1, 1, 3, 3, 10, 24, 24, 86, 226, 226, 851, 2369, 5753],
    [0, 0, 1, 1, 1, 2, 2, 6, 13, 13, 45, 114, 114, 422, 1152, 2738],
    [0, 0, 0, 1, 1, 1, 1, 3, 6, 6, 20, 49, 49, 179, 481, 1123],
    [0, 0, 0, 0, 1, 1, 1, 2, 3, 3, 10, 24, 24, 86, 226, 515],
    [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 4, 10, 10, 35, 90, 201],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 3, 6, 6, 20, 49, 104],
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 3, 10, 24, 49],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 4, 10, 20],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 3, 6, 10],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem tA_ok : ∀ i p, i ≤ p → p ≤ 15 → look tA i p = F (seg wA i p) := fun i p h1 h2 ↦
  table_ok (w := wA) (by decide) (by decide +kernel) (p - i) i p le_rfl h1 h2

theorem tB_ok : ∀ i p, i ≤ p → p ≤ 15 → look tB i p = F (seg wB i p) := fun i p h1 h2 ↦
  table_ok (w := wB) (by decide) (by decide +kernel) (p - i) i p le_rfl h1 h2

/-- Values of `h m` on the suffixes of `wA`. -/
def sA : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [13068, 5182, 2273, 856, 410, 181, 70, 35, 15, 5, 1, 1, 1, 1, 1, 0],
    [23577, 9266, 4024, 1507, 707, 303, 112, 56, 26, 11, 4, 3, 2, 1, 0, 0],
    [30246, 11724, 5008, 1853, 845, 351, 125, 62, 30, 14, 6, 3, 1, 0, 0, 0],
    [32783, 12483, 5214, 1893, 837, 340, 120, 57, 26, 11, 4, 1, 0, 0, 0, 0],
    [31172, 11605, 4710, 1668, 711, 282, 99, 42, 16, 5, 1, 0, 0, 0, 0, 0],
    [26138, 9450, 3695, 1268, 511, 192, 64, 22, 6, 1, 0, 0, 0, 0, 0, 0],
    [19357, 6735, 2505, 823, 302, 101, 29, 7, 1, 0, 0, 0, 0, 0, 0, 0],
    [12609, 4169, 1445, 443, 140, 38, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [7125, 2196, 686, 187, 47, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [3417, 953, 255, 57, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1348, 325, 69, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [418, 81, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [95, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [14, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Values of `h m` on the suffixes of `wB`. -/
def sB : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [13838, 5753, 2738, 1123, 515, 201, 104, 49, 20, 10, 4, 1, 1, 1, 1, 0],
    [25638, 10517, 4914, 1985, 893, 344, 172, 78, 30, 15, 7, 3, 2, 1, 0, 0],
    [34263, 13783, 6270, 2477, 1083, 408, 194, 84, 31, 15, 7, 3, 1, 0, 0, 0],
    [38433, 15086, 6637, 2549, 1074, 392, 175, 72, 26, 11, 4, 1, 0, 0, 0, 0],
    [37142, 14139, 5964, 2208, 886, 310, 127, 48, 16, 5, 1, 0, 0, 0, 0, 0],
    [31228, 11439, 4574, 1613, 606, 200, 72, 23, 6, 1, 0, 0, 0, 0, 0, 0],
    [22937, 8007, 2992, 989, 339, 102, 30, 7, 1, 0, 0, 0, 0, 0, 0, 0],
    [14647, 4810, 1647, 498, 149, 38, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [8048, 2442, 745, 198, 48, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [3739, 1021, 266, 58, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1429, 337, 70, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [431, 82, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [96, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [14, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem hA {m : ℕ} (hm : m ≤ 15) : look sA m 0 = h m wA :=
  hOk_eq (w := wA) (T := look tA) (by decide +kernel) tA_ok m hm 0 (by omega)

theorem hB {m : ℕ} (hm : m ≤ 15) : look sB m 0 = h m wB :=
  hOk_eq (w := wB) (T := look tB) (by decide +kernel) tB_ok m hm 0 (by omega)

theorem h_le (m : ℕ) : h m wA ≤ h m wB := by
  rcases Nat.lt_or_ge 15 m with hm | hm
  · rw [h_zero m wA hm]; exact Nat.zero_le _
  · rw [← hA hm, ← hB hm]
    have : ∀ m < 16, look sA m 0 ≤ look sB m 0 := by decide
    exact this m (by omega)

theorem h_lt : h 1 wA < h 1 wB := by
  rw [← hA (by omega), ← hB (by omega)]; decide

theorem F_wA : F wA = 13068 := by
  have := tA_ok 0 15 (by omega) le_rfl
  exact this.symm

theorem F_wB : F wB = 13838 := by
  have := tB_ok 0 15 (by omega) le_rfl
  exact this.symm

end SockA
