import Proofs.ShQueue
import Proofs.ShLast

/-!
# Iterations of the device and runs in normal form
-/

namespace ShQ

/-- The configuration reached after the run `r` when `m` cards of the next block have been pushed
and shuffled as described by `t`. -/
structure Inv (f : ℕ → ℕ → ℕ) (π : List ℕ) (r : List (List ℕ)) (t : List ℕ) (m : ℕ) (c : Conf) :
    Prop where
  good : ∀ u ∈ r, Good u
  ent : ∀ e ∈ t, e ≤ 2
  len : t.length = m / 2
  head : t.headD 0 ≤ m % 2 + c.shuffled.toNat
  le : tot r + m ≤ π.length
  inp : c.inp = π.drop (tot r + m)
  dl : c.dev.length = m
  dev : ∀ i, 1 ≤ i → i ≤ m → c.dev[pos f t i - 1]? = π[tot r + i - 1]?
  ol : c.out.length = tot r
  out : ∀ i, 1 ≤ i → i ≤ tot r → c.out[op f r i - 1]? = π[i - 1]?

section
variable {f : ℕ → ℕ → ℕ} {σ : ℕ → List ℕ} {π : List ℕ} {r : List (List ℕ)} {t : List ℕ} {m : ℕ}

lemma Inv.push (hf : Meth f) {x : ℕ} {s d o : List ℕ} {b : Bool}
    (h : Inv f π r t m ⟨x :: s, d, o, b⟩) :
    Inv f π r (if m % 2 = 1 then 0 :: t else t) (m + 1) ⟨s, d ++ [x], o, false⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  dsimp only at *
  have hx : π[tot r + m]? = some x := by
    have := congrArg (fun l => l[0]?) h6
    simpa using this.symm
  have hlt : tot r + m < π.length := by
    by_contra hh
    rw [List.getElem?_eq_none (by omega)] at hx
    simp at hx
  have hs : s = π.drop (tot r + (m + 1)) := by
    have := congrArg List.tail h6
    simpa [List.tail_drop, Nat.add_assoc] using this
  have hp : ∀ i, pos f (if m % 2 = 1 then 0 :: t else t) i = pos f t i := by
    intro i; split_ifs
    · exact pos_zero t i
    · rfl
  refine ⟨h1, ?_, ?_, ?_, by omega, hs, by simp [h7], ?_, h9, h10⟩
  · split_ifs
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · omega
      · exact h2 e he
    · exact h2
  · split_ifs
    · simp only [List.length_cons]; omega
    · omega
  · split_ifs with hm
    · simp
    · have : b.toNat ≤ 1 := Bool.toNat_le b
      simp only [Bool.toNat_false]
      omega
  · intro i hi1 hi2
    dsimp only
    rw [hp]
    by_cases hi : i ≤ m
    · have := hf.pos_mem t hi1 hi (by omega)
      rw [List.getElem?_append_left (by omega)]
      exact h8 i hi1 hi
    · have : i = m + 1 := by omega
      subst this
      rw [pos_big t (by omega), show tot r + (m + 1) - 1 = tot r + m by omega, hx,
        List.getElem?_append_right (by omega)]
      simp [h7]

lemma rearr_get (hσ : Fits σ f) {d : List ℕ} (hd : 2 ≤ d.length) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ d.length) : (rearr (σ d.length) d)[ext f d.length j - 1]? = d[j - 1]? := by
  rw [rearr, List.getElem?_map, (hσ _ hd).2 j h1 h2]
  simp only [Option.map_some]
  rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]

lemma Inv.shuffle (hf : Meth f) (hσ : Fits σ f) {e : ℕ} {s d o : List ℕ}
    (h : Inv f π r (e :: t) m ⟨s, d, o, false⟩) :
    Inv f π r ((e + 1) :: t) m ⟨s, rearr (σ d.length) d, o, true⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  dsimp only at *
  simp only [List.length_cons] at h3
  simp only [List.headD_cons, Bool.toNat_false] at h4
  have hm : 2 ≤ m := by omega
  refine ⟨h1, ?_, by simpa using h3, by simp; omega, h5, h6, ?_, ?_, h9, h10⟩
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · exact h2 a (List.mem_cons_of_mem _ ha)
  · dsimp only
    rw [rearr, List.length_map, (hσ _ (by omega)).1, h7]
  · intro i hi1 hi2
    dsimp only
    have hp := hf.pos_mem (e :: t) hi1 hi2 (by simp only [List.length_cons]; omega)
    have : pos f ((e + 1) :: t) i = ext f d.length (pos f (e :: t) i) := by
      rw [pos_cons, pos_cons, ext, h7, ← h3]
      by_cases hi : i ≤ 2 * (t.length + 1)
      · rw [ite_eq_left hi, ite_eq_left hi]
        have a := hf.pos_mem t hi1 hi (by omega)
        have b := hf.iter e a.1 a.2
        rw [ite_eq_left b.2, Function.iterate_succ_apply']
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]
    rw [this, rearr_get hσ (by omega) hp.1 (by omega)]
    exact h8 i hi1 hi2

lemma Inv.pop (hf : Meth f) {s d o : List ℕ} {b : Bool} (h : Inv f π r t m ⟨s, d, o, b⟩)
    {r' : List (List ℕ)} (g : ∀ u ∈ r', Good u) (hr : tot r' = tot r + m)
    (ho : ∀ i, op f r' i = if i ≤ tot r then op f r i else tot r + pos f t (i - tot r)) :
    Inv f π r' [] 0 ⟨s, [], o ++ d, false⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  dsimp only at *
  refine ⟨g, by simp, by simp, by simp, by omega, by rw [hr]; exact h6, rfl, ?_, ?_, ?_⟩
  · intro i _ _; omega
  · simp only [List.length_append]; omega
  · intro i hi1 hi2
    dsimp only
    rw [ho]
    split_ifs with hi
    · have := hf.op_mem r hi1 hi
      rw [List.getElem?_append_left (by omega)]
      exact h10 i hi1 hi
    · have := hf.pos_mem t (i := i - tot r) (m := m) (by omega) (by omega) (by omega)
      rw [List.getElem?_append_right (by omega),
        show tot r + pos f t (i - tot r) - 1 - o.length = pos f t (i - tot r) - 1 by omega,
        h8 _ (by omega) (by omega)]
      congr 1
      omega

lemma Inv.size_le {c : Conf} (h : Inv f π r t m c) (hm : 1 ≤ m) : size t ≤ m := by
  have h3 := h.len
  have h4 := h.head
  have : c.shuffled.toNat ≤ 1 := Bool.toNat_le _
  rcases t with _ | ⟨e, s⟩
  · simpa [size] using hm
  · simp only [size, List.length_cons, List.headD_cons] at *
    omega

lemma Inv.step (hf : Meth f) (hσ : Fits σ f) {c c' : Conf} (h : Inv f π r t m c)
    (hs : Step σ c c') : ∃ r' t' m', Inv f π r' t' m' c' := by
  cases hs with
  | push x s d o b => exact ⟨_, _, _, h.push hf⟩
  | shuffle s d o hd =>
    have h3 := h.len
    have h7 := h.dl
    dsimp only at h7
    rcases t with _ | ⟨e, s⟩
    · simp only [List.length_nil] at h3; omega
    · exact ⟨_, _, _, h.shuffle hf hσ⟩
  | pop s d o b hd =>
    have h7 := h.dl
    have : 1 ≤ m := by
      rw [← h7]; exact List.length_pos_iff.2 hd
    obtain ⟨r', a1, a2, a3⟩ := hf.norm t h.ent (h.size_le this) r h.good
    exact ⟨_, _, _, h.pop hf a1 a2 a3⟩

lemma inv_start (π : List ℕ) : Inv f π [] [] 0 ⟨π, [], [], false⟩ :=
  ⟨by simp, by simp, by simp, by simp, by simp [tot], by simp [tot], rfl,
    fun i _ _ => by omega, rfl, fun i _ h => by simp only [tot] at h; omega⟩

/-- A sortable input is given by a run in normal form. -/
lemma run_of_sortable (hf : Meth f) (hσ : Fits σ f) (h : Sortable σ π) :
    ∃ r, (∀ u ∈ r, Good u) ∧ tot r = π.length ∧ π = (List.range' 1 π.length).map (op f r) := by
  have key : ∀ c, Relation.ReflTransGen (Step σ) ⟨π, [], [], false⟩ c →
      ∃ r t m, Inv f π r t m c := by
    intro c hc
    induction hc with
    | refl => exact ⟨_, _, _, inv_start π⟩
    | tail _ hs ih =>
      obtain ⟨r, t, m, hi⟩ := ih
      exact hi.step hf hσ hs
  obtain ⟨r, t, m, hi⟩ := key _ h
  have hm : m = 0 := hi.dl.symm
  subst hm
  have hl : π.length ≤ tot r := by
    have := hi.inp
    simp only [Nat.add_zero] at this
    exact List.drop_eq_nil_iff.1 this.symm
  have hl' := hi.le
  have hr : tot r = π.length := by omega
  refine ⟨r, hi.good, hr, List.ext_getElem? fun k => ?_⟩
  by_cases hk : k < π.length
  · have a := hi.out (k + 1) (by omega) (by omega)
    have b := hf.op_mem r (i := k + 1) (by omega) (by omega)
    dsimp only at a
    rw [Nat.add_sub_cancel, List.getElem?_range' (by omega)] at a
    rw [← a, List.getElem?_map, List.getElem?_range' hk]
    simp only [Option.map_some, Option.some.injEq]
    rw [show 1 + 1 * k = k + 1 by omega]
    omega
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

lemma Inv.exists_push (hf : Meth f) {c : Conf} (h : Inv f π r t m c) (hl : tot r + m < π.length) :
    ∃ c', Step σ c c' ∧ c'.shuffled = false ∧
      Inv f π r (if m % 2 = 1 then 0 :: t else t) (m + 1) c' := by
  obtain ⟨inp, d, o, b⟩ := c
  rcases inp with _ | ⟨x, s⟩
  · have := h.inp
    dsimp only at this
    have := List.drop_eq_nil_iff.1 this.symm
    omega
  · exact ⟨_, Step.push x s d o b, rfl, h.push hf⟩

lemma Inv.exists_shuffle (hf : Meth f) (hσ : Fits σ f) {c : Conf} {e : ℕ}
    (h : Inv f π r (e :: t) m c) (hc : c.shuffled = false) :
    ∃ c', Step σ c c' ∧ Inv f π r ((e + 1) :: t) m c' := by
  obtain ⟨inp, d, o, b⟩ := c
  dsimp only at hc
  subst hc
  have h3 := h.len
  have h7 := h.dl
  simp only [List.length_cons] at h3 h7
  exact ⟨_, Step.shuffle inp d o (by omega), h.shuffle hf hσ⟩

/-- Building a block up to its largest even size. -/
lemma Inv.half (hf : Meth f) (hσ : Fits σ f) {c : Conf} {e : ℕ} (he : e ≤ 1)
    (h : Inv f π r t (2 * t.length + 1) c) (hl : tot r + (2 * t.length + 2) ≤ π.length) :
    ∃ c', Relation.ReflTransGen (Step σ) c c' ∧ Inv f π r (e :: t) (2 * t.length + 2) c' := by
  obtain ⟨c₁, s₁, b₁, h₁⟩ := h.exists_push (σ := σ) hf (by omega)
  rw [ite_eq_left (by omega)] at h₁
  have : e = 0 ∨ e = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨c₁, .single s₁, h₁⟩
  · obtain ⟨c₂, s₂, h₂⟩ := h₁.exists_shuffle hf hσ b₁
    exact ⟨c₂, .tail (.single s₁) s₂, h₂⟩

lemma exists_full (hf : Meth f) (hσ : Fits σ f) {c : Conf} (h : Inv f π r [] 0 c) :
    ∀ t : List ℕ, (∀ e ∈ t, e ≤ 2) → tot r + (2 * t.length + 1) ≤ π.length →
      ∃ c', Relation.ReflTransGen (Step σ) c c' ∧ Inv f π r t (2 * t.length + 1) c' := by
  intro t
  induction t with
  | nil =>
    intro _ hl
    obtain ⟨c₁, s₁, -, h₁⟩ := h.exists_push (σ := σ) hf (by simp at hl; omega)
    exact ⟨c₁, .single s₁, by simpa using h₁⟩
  | cons e s ih =>
    intro he hl
    simp only [List.length_cons] at hl
    obtain ⟨c₁, s₁, h₁⟩ := ih (fun x hx => he x (List.mem_cons_of_mem _ hx)) (by omega)
    have he2 := he e (by simp)
    obtain ⟨c₂, s₂, h₂⟩ := h₁.half hf hσ (e := min e 1) (by omega) (by omega)
    obtain ⟨c₃, s₃, b₃, h₃⟩ := h₂.exists_push (σ := σ) hf (by omega)
    rw [ite_eq_right (by omega)] at h₃
    have : e ≤ 1 ∨ e = 2 := by omega
    rcases this with h4 | rfl
    · rw [show min e 1 = e by omega] at h₃
      exact ⟨c₃, (s₁.trans s₂).tail s₃, h₃⟩
    · obtain ⟨c₄, s₄, h₄⟩ := h₃.exists_shuffle hf hσ b₃
      exact ⟨c₄, ((s₁.trans s₂).tail s₃).tail s₄, h₄⟩

lemma exists_block (hf : Meth f) (hσ : Fits σ f) {c : Conf} (h : Inv f π r [] 0 c) (g : Good t)
    (hl : tot r + size t ≤ π.length) :
    ∃ c', Relation.ReflTransGen (Step σ) c c' ∧ Inv f π (t :: r) [] 0 c' ∧ c'.dev = [] ∧
      c'.shuffled = false := by
  have fin : ∀ c₁, Relation.ReflTransGen (Step σ) c c₁ → Inv f π r t (size t) c₁ →
      ∃ c', Relation.ReflTransGen (Step σ) c c' ∧ Inv f π (t :: r) [] 0 c' ∧ c'.dev = [] ∧
        c'.shuffled = false := by
    rintro ⟨s, d, o, b⟩ s₁ h₁
    have hd : d ≠ [] := by
      have := h₁.dl
      have := size_pos t
      rintro rfl
      simp at *
      omega
    refine ⟨_, s₁.tail (Step.pop s d o b hd), h₁.pop hf ?_ rfl fun i => rfl, rfl, rfl⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact g
    · exact h.good u hu
  rcases Good.kind g with rfl | ⟨s, rfl⟩ | ⟨s, rfl, hs⟩
  · obtain ⟨c₁, s₁, h₁⟩ := exists_full hf hσ h [] (by simp) (by simpa [size] using hl)
    exact fin c₁ s₁ h₁
  · obtain ⟨c₁, s₁, h₁⟩ := exists_full hf hσ h s (fun x hx => g.1 x (List.mem_cons_of_mem _ hx))
      (by simp only [size] at hl; omega)
    obtain ⟨c₂, s₂, h₂⟩ := h₁.half hf hσ (e := 1) le_rfl (by simp only [size] at hl; omega)
    exact fin c₂ (s₁.trans s₂) h₂
  · obtain ⟨c₁, s₁, h₁⟩ := exists_full hf hσ h (2 :: s) g.1
      (by simp only [size, List.length_cons] at *; omega)
    exact fin c₁ s₁ h₁

lemma exists_run (hf : Meth f) (hσ : Fits σ f) (π : List ℕ) : ∀ r : List (List ℕ),
    (∀ u ∈ r, Good u) → tot r ≤ π.length → ∃ c, Inv f π r [] 0 c ∧ c.dev = [] ∧
      c.shuffled = false ∧ Relation.ReflTransGen (Step σ) ⟨π, [], [], false⟩ c := by
  intro r
  induction r with
  | nil => intro _ _; exact ⟨_, inv_start π, rfl, rfl, .refl⟩
  | cons t r ih =>
    intro g hl
    simp only [tot] at hl
    obtain ⟨c, h1, -, -, h4⟩ := ih (fun u hu => g u (List.mem_cons_of_mem _ hu)) (by omega)
    obtain ⟨c', a1, a2, a3, a4⟩ := exists_block hf hσ h1 (g t (by simp)) (by omega)
    exact ⟨c', a2, a3, a4, h4.trans a1⟩

/-- The permutation sorted by a run. -/
def perm (f : ℕ → ℕ → ℕ) (n : ℕ) (r : List (List ℕ)) : List ℕ := (List.range' 1 n).map (op f r)

lemma perm_perm (hf : Meth f) (r : List (List ℕ)) :
    (perm f (tot r) r).Perm (List.range' 1 (tot r)) := by
  refine (List.subperm_of_subset ?_ ?_).perm_of_length_le (by simp [perm])
  · refine List.Nodup.map_on ?_ List.nodup_range'
    intro a ha b hb hab
    simp only [List.mem_range'_1] at ha hb
    exact hf.op_inj r (by omega) (by omega) (by omega) (by omega) hab
  · intro x hx
    simp only [perm, List.mem_map, List.mem_range'_1] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    have := hf.op_mem r (i := a) (by omega) (by omega)
    omega

lemma sortable_perm (hf : Meth f) (hσ : Fits σ f) (g : ∀ u ∈ r, Good u) :
    Sortable σ (perm f (tot r) r) := by
  have hl : (perm f (tot r) r).length = tot r := by simp [perm]
  obtain ⟨⟨s, d, o, b⟩, h1, h2, h3, h4⟩ := exists_run hf hσ (perm f (tot r) r) r g (by omega)
  dsimp only at h2 h3
  subst h2 h3
  have hs : s = [] := by
    have := h1.inp
    dsimp only at this
    rw [this, List.drop_eq_nil_iff]
    omega
  have ho : o = List.range' 1 (perm f (tot r) r).length := by
    have hol := h1.ol
    dsimp only at hol
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < tot r
    · have hmem : k + 1 ∈ perm f (tot r) r := by
        rw [(perm_perm hf r).mem_iff, List.mem_range'_1]; omega
      simp only [perm, List.mem_map, List.mem_range'_1] at hmem
      obtain ⟨i, hi, hik⟩ := hmem
      have := h1.out i (by omega) (by omega)
      dsimp only at this
      rw [hik, Nat.add_sub_cancel] at this
      rw [this, hl, List.getElem?_range' hk, perm, List.getElem?_map,
        List.getElem?_range' (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [show 1 + 1 * (i - 1) = i by omega, hik]
      omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hl]; omega)]
  subst hs
  rw [ho] at h4
  exact h4

/-- The runs in normal form with `n` cards. -/
def Runs (n : ℕ) : Set (List (List ℕ)) := {r | (∀ u ∈ r, Good u) ∧ tot r = n}

theorem sortSet_eq (hf : Meth f) (hσ : Fits σ f) (n : ℕ) : SortSet σ n = perm f n '' Runs n := by
  ext π
  constructor
  · rintro ⟨h1, h2⟩
    have hl : π.length = n := by simpa using h1.length_eq
    obtain ⟨r, a1, a2, a3⟩ := run_of_sortable hf hσ h2
    exact ⟨r, ⟨a1, a2.trans hl⟩, by rw [perm, ← hl]; exact a3.symm⟩
  · rintro ⟨r, ⟨a1, rfl⟩, rfl⟩
    exact ⟨perm_perm hf r, sortable_perm hf hσ a1⟩

/-- The number of sortable permutations does not depend on the method. -/
theorem ncard_sortSet (hf : Meth f) (hl : LastEq f) (hσ : Fits σ f) (n : ℕ) :
    (SortSet σ n).ncard = (Runs n).ncard := by
  rw [sortSet_eq hf hσ]
  suffices h : Set.InjOn (perm f n) (Runs n) by
    rw [Set.ncard, Set.ncard, h.encard_image]
  rintro r ⟨g, rfl⟩ r' ⟨g', h'⟩ h
  refine hf.uniq hl r r' g g' h'.symm fun i hi1 hi2 => ?_
  have := congrArg (fun l => l[i - 1]?) h
  simp only [perm, List.getElem?_map, List.getElem?_range' (show i - 1 < tot r by omega),
    Option.map_some, Option.some.injEq, show 1 + 1 * (i - 1) = i by omega] at this
  exact this

end

end ShQ
