import Proofs.ContactSix

/-!
# Next to an interior neck one boundary touches the diagonal again

A tight set is a set whose runs start where `B` touches the diagonal and end where `T` touches the
diagonal. If there is exactly one such set of each rank, then the sizes on the two sides of a neck
give a tiling of an interval, and one of the two sides has a set of rank one.
-/

namespace Contacts

open Finset

variable {T B : Finset ℕ}

/-! ### The additive lemma -/

lemma run_step {A B A0 B0 : ℕ → Prop} {L R : ℕ} (hA : ∀ a, A a → a ≤ L) (hB : ∀ b, B b → b ≤ R)
    (AL : A L) (BR : B R) (A00 : A 0) (B00 : B 0) (sA : ∀ a, A0 a → A a) (sB : ∀ b, B0 b → B b)
    (nB : ¬ B0 R) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (dir : ∀ a b a' b', A a → B b → A a' → B b' → a + b = a' + b' → a = a')
    (cov : ∀ y ≤ 1 + L + R, (∃ a b, A0 a ∧ B0 b ∧ y = a + b) ∨ ∃ a b, A a ∧ B b ∧ y = 1 + a + b)
    (h1 : A (L - 1)) : A 1 := by
  classical
  have hex : ∃ b, 1 ≤ b ∧ b ≤ R ∧ B (R - b) := ⟨R, hR, le_rfl, by simpa using B00⟩
  obtain ⟨hb1, hbR, hbB⟩ := Nat.find_spec hex
  have hmin : ∀ c, B c → c < R → c + Nat.find hex ≤ R := by
    intro c hc hcR
    have := Nat.find_min' hex (m := R - c)
      ⟨by omega, by omega, by rwa [show R - (R - c) = c by omega]⟩
    omega
  generalize Nat.find hex = b at hb1 hbR hbB hmin
  have hb2 : 2 ≤ b := by
    by_contra h
    obtain rfl : b = 1 := by omega
    have := dir _ _ _ _ h1 BR AL hbB (by omega)
    omega
  have key : ∀ s t, L - t = s → A t → ¬ A (t + 1) → ∀ j < b, j ≤ t ∧ A (t - j) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ihs =>
      intro t hts ht ht1 j
      induction j with
      | zero => intro _; exact ⟨Nat.zero_le _, ht⟩
      | succ j ihj =>
        intro hj
        obtain ⟨hjt, hAj⟩ := ihj (by omega)
        have htL := hA t ht
        rcases cov (t + R - j) (by omega) with ⟨a0, b0, h2, h3, h4⟩ | ⟨a, c, h2, h3, h4⟩
        · exfalso
          have h5 := dir _ _ _ _ hAj BR (sA _ h2) (sB _ h3) (by omega)
          obtain rfl : b0 = R := by omega
          exact nB h3
        · have hcR := hB c h3
          rcases hcR.eq_or_lt with rfl | hcR
          · exact ⟨by omega, by rwa [show t - (j + 1) = a by omega]⟩
          · exfalso
            have h5 := hmin c h3 hcR
            have hrun : ∃ u, a ≤ u ∧ ¬ A (u + 1) :=
              ⟨L, hA a h2, fun h => by have := hA _ h; omega⟩
            obtain ⟨hu1, hu2⟩ := Nat.find_spec hrun
            have hu3 : ∀ x, a ≤ x → x ≤ Nat.find hrun → A x := by
              intro x hx
              induction x, hx using Nat.le_induction with
              | base => intro _; exact h2
              | succ x hx _ =>
                intro hxu
                by_contra h
                exact Nat.find_min hrun (show x < _ by omega) ⟨hx, h⟩
            generalize Nat.find hrun = u at hu1 hu2 hu3
            have hu := hu3 u hu1 le_rfl
            have huL := hA u hu
            have ih := ihs (L - u) (by omega) u rfl hu hu2
            have ih' : ∀ x, u < x + b → x ≤ u → A x := fun x hx hxu => by
              have := (ih (u - x) (by omega)).2
              rwa [show u - (u - x) = x by omega] at this
            have h6 : u < a + b := by
              by_contra h
              have h7 := dir _ _ _ _ (hu3 (u - b) (by omega) (by omega)) BR hu hbB (by omega)
              omega
            by_cases h7 : a + (j + 1) ≤ u
            · have h8 := dir _ _ _ _ (hu3 (a + (j + 1)) (by omega) h7) h3 ht BR (by omega)
              omega
            · have h8 := dir _ _ _ _ (ih' (a + (j + 1) - b) (by omega) (by omega)) h3 ht hbB
                (by omega)
              exact ht1 (ih' (t + 1) (by omega) (by omega))
  by_contra h
  have := (key _ 0 rfl A00 h 1 (by omega)).1
  omega

/-- **The additive lemma.** -/
lemma additive {A B A0 B0 : ℕ → Prop} {L R : ℕ} (hA : ∀ a, A a → a ≤ L) (hB : ∀ b, B b → b ≤ R)
    (AL : A L) (BR : B R) (A00 : A 0) (B00 : B 0) (sA : ∀ a, A0 a → A a) (sB : ∀ b, B0 b → B b)
    (nA : ¬ A0 L) (nB : ¬ B0 R) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (dir : ∀ a b a' b', A a → B b → A a' → B b' → a + b = a' + b' → a = a')
    (cov : ∀ y ≤ 1 + L + R, (∃ a b, A0 a ∧ B0 b ∧ y = a + b) ∨ ∃ a b, A a ∧ B b ∧ y = 1 + a + b) :
    A 1 ∨ B 1 := by
  rcases cov (L + R) (by omega) with ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩
  · have h4 := hA _ (sA _ h1)
    have h5 := hB _ (sB _ h2)
    obtain rfl : a = L := by omega
    exact absurd h1 nA
  · have h4 := hA _ h1
    have h5 := hB _ h2
    by_cases h6 : a = L
    · right
      refine run_step hB hA BR AL B00 A00 sB sA nA hL hR (fun a b a' b' g1 g2 g3 g4 g5 => ?_)
        (fun y hy => ?_) (by rwa [show R - 1 = b by omega])
      · have := dir _ _ _ _ g2 g1 g4 g3 (by omega); omega
      · rcases cov y (by omega) with ⟨a, b, g1, g2, g3⟩ | ⟨a, b, g1, g2, g3⟩
        · exact Or.inl ⟨b, a, g2, g1, by omega⟩
        · exact Or.inr ⟨b, a, g2, g1, by omega⟩
    · left
      exact run_step hA hB AL BR A00 B00 sA sB nB hR hL dir cov (by rwa [show L - 1 = a by omega])

/-! ### Closed sets -/

/-- Runs of `S` start where `B` touches the diagonal and end where `T` touches the diagonal. -/
def Cl (T B S : Finset ℕ) : Prop :=
  (∀ x, x + 1 ∈ S → x ∉ S → 2 * ht B (x + 1) = x + 1) ∧
    ∀ x ∈ S, x + 1 ∉ S → 2 * ht T (x + 1) = x + 1

lemma Cl.union {S S' : Finset ℕ} (h : Cl T B S) (h' : Cl T B S') : Cl T B (S ∪ S') := by
  constructor
  · intro x hx hn
    rw [mem_union, not_or] at hn
    rcases mem_union.1 hx with h1 | h1
    · exact h.1 x h1 hn.1
    · exact h'.1 x h1 hn.2
  · intro x hx hn
    rw [mem_union, not_or] at hn
    rcases mem_union.1 hx with h1 | h1
    · exact h.2 x h1 hn.1
    · exact h'.2 x h1 hn.2

lemma Cl.inter {S S' : Finset ℕ} (h : Cl T B S) (h' : Cl T B S') : Cl T B (S ∩ S') := by
  constructor
  · intro x hx hn
    have hx := mem_inter.1 hx
    by_cases h1 : x ∈ S
    · exact h'.1 x hx.2 fun h2 => hn (mem_inter.2 ⟨h1, h2⟩)
    · exact h.1 x hx.1 h1
  · intro x hx hn
    have hx := mem_inter.1 hx
    by_cases h1 : x + 1 ∈ S
    · exact h'.2 x hx.2 fun h2 => hn (mem_inter.2 ⟨h1, h2⟩)
    · exact h.2 x hx.1 h1

/-- An interval that starts and ends at touching points is closed. -/
lemma Cl.Ico {a b : ℕ} (ha : 2 * ht B a = a) (hb : 2 * ht T b = b) : Cl T B (Ico a b) := by
  constructor
  · intro x hx hn
    rw [Finset.mem_Ico] at hx hn
    obtain rfl : a = x + 1 := by omega
    exact ha
  · intro x hx hn
    rw [Finset.mem_Ico] at hx hn
    obtain rfl : b = x + 1 := by omega
    exact hb

/-- A path has at most half of the elements of a closed set. -/
lemma Cl.path {m : ℕ} {S P : Finset ℕ} (h : Cl T B S) (hP : P ∈ Paths m T B) : ∀ i ≤ m,
    (i ∈ S → 2 * ht (P ∩ S) i + i ≤ ht S i + 2 * ht P i) ∧ (i ∉ S → 2 * ht (P ∩ S) i ≤ ht S i) := by
  obtain ⟨-, -, hb⟩ := mem_Paths.1 hP
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨b1, b2⟩ := hb (i + 1) hi
    by_cases h1 : i ∈ S
    · have h2 := ih1 h1
      have h3 := ht_succ_mem h1
      have h4 : 2 * ht (P ∩ S) (i + 1) + (i + 1) ≤ ht S (i + 1) + 2 * ht P (i + 1) := by
        by_cases h5 : i ∈ P
        · have h6 := ht_succ_mem h5
          have h7 := ht_succ_mem (mem_inter.2 ⟨h5, h1⟩)
          omega
        · have h6 := ht_succ_notMem h5
          have h7 := ht_succ_notMem (S := P ∩ S) fun h => h5 (mem_inter.1 h).1
          omega
      refine ⟨fun _ => h4, fun h5 => ?_⟩
      have := h.2 i h1 h5
      omega
    · have h2 := ih2 h1
      have h3 := ht_succ_notMem h1
      have h7 := ht_succ_notMem (S := P ∩ S) fun h => h1 (mem_inter.1 h).2
      refine ⟨fun h5 => ?_, fun _ => by omega⟩
      have := h.1 i h5 h1
      omega

lemma Cl.tight {m : ℕ} (hO : OneTight m T B) {S : Finset ℕ} (h : Cl T B S) (hS : S ⊆ range m) :
    Tight m T B S := by
  have h1 := hO.le S hS
  have h2 : rk m T B S ≤ S.card / 2 := by
    refine Finset.sup_le fun P hP => ?_
    have h3 := (h.path hP m le_rfl).2 fun h4 => by have := mem_range.1 (hS h4); omega
    rw [ht_eq_card hS, ht_eq_card (inter_subset_right.trans hS)] at h3
    omega
  exact ⟨hS, by omega⟩

lemma ht_full {S : Finset ℕ} {a j : ℕ} (haj : a ≤ j) (h : ht S a + (j - a) ≤ ht S j) :
    ∀ x, a ≤ x → x < j → x ∈ S := by
  intro x h1 h2
  by_contra h3
  have h4 := ht_succ_notMem h3
  have h5 := ht_lip S h1
  have h6 := ht_lip S (show x + 1 ≤ j by omega)
  omega

lemma inter_range_succ_notMem {A : Finset ℕ} {i : ℕ} (h : i ∉ A) :
    A ∩ range (i + 1) = A ∩ range i := by
  ext x
  simp only [mem_inter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    have : x ≠ i := fun h3 => h (h3 ▸ h1)
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

/-- The greedy path for `A`. -/
lemma greedy {m : ℕ} (hR : Region m T B) (dT : ∀ i ≤ m, i ≤ 2 * ht T i)
    (dB : ∀ i ≤ m, 2 * ht B i ≤ i) (A : Finset ℕ) : ∀ i ≤ m, ∃ h c a d, Reach T B A i h c ∧
      ht A i ≤ 2 * c ∧ (ht A i = 2 * c → Cl T B (A ∩ range i)) ∧ a ≤ i ∧ ht A a ≤ 2 * d ∧
      (ht A a = 2 * d → Cl T B (A ∩ range a)) ∧ ht B a ≤ h ∧ c + ht B a = d + h := by
  have hO := hR.ord
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : Cl T B (A ∩ range 0) := by constructor <;> simp
    exact ⟨0, 0, 0, 0, ⟨∅, by simp [PP_zero], Nat.zero_le _⟩, by simp, fun _ => h0, le_rfl, by simp,
      fun _ => h0, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨h, c, a, d, hr, h1, h2, h3, h4, h5, h6, h7⟩ := ih (by omega)
    obtain ⟨r1, r2⟩ : Reg T B i h := by obtain ⟨P, h1, -⟩ := hr; exact reg_of_mem h1
    have sT := ht_step T i
    have sB := ht_step B i
    have o1 := hO (i + 1)
    by_cases hA : i ∈ A
    · have h8 := ht_succ_mem hA
      by_cases h9 : h + 1 ≤ ht T (i + 1)
      · exact ⟨h + 1, c + 1, a, d, hr.north_mem ⟨by omega, h9⟩ hA, by omega, fun _ => by omega,
          by omega, h4, h5, by omega, by omega⟩
      · have h10 := ht_lip A (show a ≤ i + 1 by omega)
        have h11 := dT (i + 1) hi
        have h12 := dB a (by omega)
        refine ⟨h, c, a, d, hr.east ⟨by omega, by omega⟩, by omega, fun h13 => ?_, by omega, h4, h5,
          h6, h7⟩
        have h14 := ht_full (S := A) (show a ≤ i + 1 by omega) (by omega)
        have h15 : A ∩ range (i + 1) = A ∩ range a ∪ Ico a (i + 1) := by
          ext x
          simp only [mem_inter, mem_union, mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨g1, g2⟩
            rcases Nat.lt_or_ge x a with g3 | g3
            · exact Or.inl ⟨g1, g3⟩
            · exact Or.inr ⟨g3, g2⟩
          · rintro (⟨g1, g2⟩ | ⟨g1, g2⟩)
            · exact ⟨g1, by omega⟩
            · exact ⟨h14 x g1 g2, g2⟩
        rw [h15]
        exact (h5 (by omega)).union (Cl.Ico (by omega) (by omega))
    · have h8 := ht_succ_notMem hA
      have h9 := inter_range_succ_notMem hA
      by_cases h10 : ht B (i + 1) ≤ h
      · refine ⟨h, c, a, d, hr.east ⟨h10, by omega⟩, by omega, fun h11 => ?_, by omega, h4, h5, h6,
          h7⟩
        rw [h9]; exact h2 (by omega)
      · have h11 : ht A (i + 1) = 2 * c → Cl T B (A ∩ range (i + 1)) := fun h11 => by
          rw [h9]; exact h2 (by omega)
        exact ⟨h + 1, c, i + 1, c, hr.north ⟨by omega, by omega⟩, by omega, h11, le_rfl, by omega,
          h11, by omega, by omega⟩

lemma Tight.cl {m : ℕ} (hO : OneTight m T B) (hR : Region m T B) {A : Finset ℕ}
    (hA : Tight m T B A) : Cl T B A := by
  obtain ⟨h, c, -, -, hr, h1, h2, -⟩ :=
    greedy hR (fun i hi => hO.top hR hi) (fun i hi => hO.bot hR hi) A m le_rfl
  obtain ⟨r1, r2⟩ : Reg T B m h := by obtain ⟨P, h1, -⟩ := hr; exact reg_of_mem h1
  have h3 := ht_eq_card hR.subT
  have h4 := ht_eq_card hR.subB
  have h5 := hR.card
  obtain rfl : h = T.card := by omega
  have h6 := hr.le_rk
  have h7 := hA.2
  rw [ht_eq_card hA.1] at h1 h2
  rw [inter_eq_left.2 hA.1] at h2
  exact h2 (by omega)

/-! ### The two sides of a neck -/

theorem touchLemma : TouchLemma := by
  intro m k T B hR hO hk hkm hB hT
  have hlen := hO.len
  have cT := ht_eq_card hR.subT
  have cB := ht_eq_card hR.subB
  have cBT := hR.card
  -- closed sets are determined by their size
  have uq : ∀ S S', Cl T B S → Cl T B S' → S ⊆ range m → S' ⊆ range m → S.card = S'.card →
      S = S' := by
    intro S S' h1 h2 h3 h4 h5
    have g1 := h1.tight hO h3
    have g2 := h2.tight hO h4
    exact hO.uniq _ _ g1 g2 (by have := g1.2; have := g2.2; omega)
  have ev : ∀ S, Cl T B S → S ⊆ range m → ∃ a, S.card = 2 * a :=
    fun S h1 h2 => ⟨_, (h1.tight hO h2).2⟩
  set N : Finset ℕ := Ico (2 * k) (2 * k + 2) with hN
  have cN : N.card = 2 := by simp [hN]
  have clN : Cl T B N := Cl.Ico (by omega) (by omega)
  have clL : Cl T B (Ico 0 (2 * k + 2)) := Cl.Ico (by simp) (by omega)
  have clR : Cl T B (Ico (2 * k) m) := Cl.Ico (by omega) (by omega)
  -- cardinalities
  have dL : ∀ S ⊆ Ico 0 (2 * k), (S ∪ N).card = S.card + 2 := fun S hS => by
    rw [card_union_of_disjoint, cN]
    rw [disjoint_left]; intro x h1 h2
    have := mem_Ico.1 (hS h1); have := mem_Ico.1 h2; omega
  have dR : ∀ S ⊆ Ico (2 * k + 2) m, (S ∪ N).card = S.card + 2 := fun S hS => by
    rw [card_union_of_disjoint, cN]
    rw [disjoint_left]; intro x h1 h2
    have := mem_Ico.1 (hS h1); have := mem_Ico.1 h2; omega
  have dLR : ∀ S ⊆ Ico 0 (2 * k), ∀ S' ⊆ Ico (2 * k + 2) m,
      ((S ∪ N) ∪ (S' ∪ N)).card = S.card + 2 + S'.card := fun S hS S' hS' => by
    have h1 : (S ∪ N) ∪ (S' ∪ N) = (S ∪ N) ∪ S' := by
      ext x; simp only [mem_union]; tauto
    rw [h1, card_union_of_disjoint, dL S hS]
    rw [disjoint_left]; intro x h1 h2
    have h3 := mem_Ico.1 (hS' h2)
    rcases mem_union.1 h1 with h4 | h4
    · have := mem_Ico.1 (hS h4); omega
    · have := mem_Ico.1 h4; omega
  have sN : N ⊆ range m := fun x hx => by have := mem_Ico.1 hx; exact mem_range.2 (by omega)
  have sL : ∀ S ⊆ Ico 0 (2 * k), S ⊆ range m := fun S hS x hx => by
    have := mem_Ico.1 (hS hx); exact mem_range.2 (by omega)
  have sR : ∀ S ⊆ Ico (2 * k + 2) m, S ⊆ range m := fun S hS x hx => by
    have := mem_Ico.1 (hS hx); exact mem_range.2 (by omega)
  have key := additive
    (A := fun a => ∃ S ⊆ Ico 0 (2 * k), Cl T B (S ∪ N) ∧ S.card = 2 * a)
    (B := fun a => ∃ S ⊆ Ico (2 * k + 2) m, Cl T B (S ∪ N) ∧ S.card = 2 * a)
    (A0 := fun a => ∃ S ⊆ Ico 0 (2 * k), Cl T B S ∧ S.card = 2 * a)
    (B0 := fun a => ∃ S ⊆ Ico (2 * k + 2) m, Cl T B S ∧ S.card = 2 * a)
    (L := k) (R := T.card - k - 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) hk ?_ ?_
  · rcases key with ⟨S, h1, h2, h3⟩ | ⟨S, h1, h2, h3⟩
    · left
      have h4 : 2 * k - 1 ∈ S := by
        by_contra h4
        have h5 : Cl T B S := by
          refine ⟨fun x hx hn => h2.1 x (mem_union_left _ hx) ?_,
            fun x hx hn => h2.2 x (mem_union_left _ hx) ?_⟩
          · intro h6
            have := mem_Ico.1 (h1 hx)
            have := mem_Ico.1 ((mem_union.1 h6).resolve_left hn)
            omega
          · intro h6
            have h7 := mem_Ico.1 (h1 hx)
            have h8 := mem_Ico.1 ((mem_union.1 h6).resolve_left hn)
            exact h4 (by rwa [show 2 * k - 1 = x by omega])
        have h6 := uq S N h5 clN (sL S h1) sN (by omega)
        have h7 : 2 * k ∈ S := by rw [h6]; exact mem_Ico.2 (by omega)
        have := mem_Ico.1 (h1 h7); omega
      have h5 : 2 * k - 2 ∈ S := by
        by_contra h5
        have h6 := h2.1 (2 * k - 2)
          (by rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega]; exact mem_union_left _ h4)
          (fun h6 => by
            have := mem_Ico.1 ((mem_union.1 h6).resolve_left h5); omega)
        omega
      rcases Nat.lt_or_ge k 2 with h6 | h6
      · obtain rfl : k = 1 := by omega
        simp
      have h7 : 2 * k - 3 ∉ S := fun h7 => by
        have h8 : ({2 * k - 3, 2 * k - 2, 2 * k - 1} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h9 := card_le_card h8
        rw [card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩] at h9
        omega
      have h8 := h2.1 (2 * k - 3)
        (by rw [show 2 * k - 3 + 1 = 2 * k - 2 by omega]; exact mem_union_left _ h5)
        (fun h6 => by have := mem_Ico.1 ((mem_union.1 h6).resolve_left h7); omega)
      rw [show 2 * k - 3 + 1 = 2 * k - 2 by omega] at h8
      omega
    · right
      have h4 : 2 * k + 2 ∈ S := by
        by_contra h4
        have h5 : Cl T B S := by
          refine ⟨fun x hx hn => h2.1 x (mem_union_left _ hx) ?_,
            fun x hx hn => h2.2 x (mem_union_left _ hx) ?_⟩
          · intro h6
            have h7 := mem_Ico.1 (h1 hx)
            have h8 := mem_Ico.1 ((mem_union.1 h6).resolve_left hn)
            exact h4 (by rwa [show 2 * k + 2 = x + 1 by omega])
          · intro h6
            have h7 := mem_Ico.1 (h1 hx)
            have h8 := mem_Ico.1 ((mem_union.1 h6).resolve_left hn)
            omega
        have h6 := uq S N h5 clN (sR S h1) sN (by omega)
        have h7 : 2 * k ∈ S := by rw [h6]; exact mem_Ico.2 (by omega)
        have := mem_Ico.1 (h1 h7); omega
      have h5 : 2 * k + 3 ∈ S := by
        by_contra h5
        have h6 := h2.2 (2 * k + 2) (mem_union_left _ h4) (fun h6 => by
          have := mem_Ico.1 ((mem_union.1 h6).resolve_left h5); omega)
        omega
      have h7 : 2 * k + 4 ∉ S := fun h7 => by
        have h8 : ({2 * k + 2, 2 * k + 3, 2 * k + 4} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h9 := card_le_card h8
        rw [card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩] at h9
        omega
      have h8 := h2.2 (2 * k + 3) (mem_union_left _ h5) (fun h6 => by
        have := mem_Ico.1 ((mem_union.1 h6).resolve_left h7); omega)
      rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega] at h8
      omega
  · rintro a ⟨S, h1, -, h3⟩
    have := card_le_card h1
    rw [Nat.card_Ico] at this; omega
  · rintro a ⟨S, h1, -, h3⟩
    have := card_le_card h1
    rw [Nat.card_Ico] at this; omega
  · refine ⟨_, Subset.rfl, ?_, by rw [Nat.card_Ico]; omega⟩
    rwa [hN, Ico_union_Ico_eq_Ico (by omega) (by omega)]
  · refine ⟨_, Subset.rfl, ?_, by rw [Nat.card_Ico]; omega⟩
    rwa [hN, union_comm, Ico_union_Ico_eq_Ico (by omega) (by omega)]
  · exact ⟨∅, empty_subset _, by rwa [empty_union], by simp⟩
  · exact ⟨∅, empty_subset _, by rwa [empty_union], by simp⟩
  · rintro a ⟨S, h1, h2, h3⟩; exact ⟨S, h1, h2.union clN, h3⟩
  · rintro a ⟨S, h1, h2, h3⟩; exact ⟨S, h1, h2.union clN, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    have h4 := eq_of_subset_of_card_le h1 (by rw [Nat.card_Ico]; omega)
    subst h4
    have h5 := h2.2 (2 * k - 1) (mem_Ico.2 (by omega)) (fun h => by have := mem_Ico.1 h; omega)
    rw [show 2 * k - 1 + 1 = 2 * k by omega] at h5
    have := hR.lt (2 * k) (by omega) (by omega)
    omega
  · rintro ⟨S, h1, h2, h3⟩
    have h4 := eq_of_subset_of_card_le h1 (by rw [Nat.card_Ico]; omega)
    subst h4
    have h5 := h2.1 (2 * k + 1) (mem_Ico.2 (by omega)) (fun h => by have := mem_Ico.1 h; omega)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h5
    have := hR.lt (2 * k + 2) (by omega) (by omega)
    omega
  · rintro a b a' b' ⟨S, h1, h2, h3⟩ ⟨U, g1, g2, g3⟩ ⟨S', h1', h2', h3'⟩ ⟨U', g1', g2', g3'⟩ hab
    have h4 := uq _ _ (h2.union g2) (h2'.union g2')
      (union_subset (union_subset (sL S h1) sN) (union_subset (sR U g1) sN))
      (union_subset (union_subset (sL S' h1') sN) (union_subset (sR U' g1') sN))
      (by rw [dLR S h1 U g1, dLR S' h1' U' g1']; omega)
    have h5 : ∀ V ⊆ Ico 0 (2 * k), ∀ W ⊆ Ico (2 * k + 2) m,
        ((V ∪ N) ∪ (W ∪ N)) ∩ Ico 0 (2 * k) = V := by
      intro V hV W hW
      ext x
      constructor
      · intro hx
        have h6 := mem_Ico.1 (mem_inter.1 hx).2
        rcases mem_union.1 (mem_inter.1 hx).1 with h7 | h7 <;> rcases mem_union.1 h7 with h8 | h8
        · exact h8
        · have := mem_Ico.1 h8; omega
        · have := mem_Ico.1 (hW h8); omega
        · have := mem_Ico.1 h8; omega
      · intro hx
        exact mem_inter.2 ⟨mem_union_left _ (mem_union_left _ hx), hV hx⟩
    have h6 : S = S' := by rw [← h5 S h1 U g1, h4, h5 S' h1' U' g1']
    subst h6; omega
  · intro y hy
    obtain ⟨D, hD, hr⟩ := hO.ex y (by omega)
    have hC := hD.cl hO hR
    have hc := hD.2
    have hDm : ∀ x ∈ D, x < m := fun x hx => mem_range.1 (hD.1 hx)
    have iL : D ∩ Ico 0 (2 * k) ⊆ Ico 0 (2 * k) := inter_subset_right
    have iR : D ∩ Ico (2 * k + 2) m ⊆ Ico (2 * k + 2) m := inter_subset_right
    by_cases h1 : 2 * k ∈ D
    · right
      have h2 : 2 * k + 1 ∈ D := by
        by_contra h2
        have := hC.2 _ h1 h2; omega
      have h3 : N ⊆ D := fun x hx => by
        have := mem_Ico.1 hx
        rcases (show x = 2 * k ∨ x = 2 * k + 1 by omega) with rfl | rfl <;> assumption
      have e1 : D ∩ Ico 0 (2 * k) ∪ N = D ∩ Ico 0 (2 * k + 2) := by
        ext x
        simp only [mem_union, mem_inter, mem_Ico, hN]
        constructor
        · rintro (⟨g1, g2⟩ | g1)
          · exact ⟨g1, by omega⟩
          · exact ⟨h3 (mem_Ico.2 g1), by omega⟩
        · rintro ⟨g1, g2⟩
          by_cases g3 : x < 2 * k
          · exact Or.inl ⟨g1, by omega⟩
          · exact Or.inr (by omega)
      have e2 : D ∩ Ico (2 * k + 2) m ∪ N = D ∩ Ico (2 * k) m := by
        ext x
        simp only [mem_union, mem_inter, mem_Ico, hN]
        constructor
        · rintro (⟨g1, g2⟩ | g1)
          · exact ⟨g1, by omega⟩
          · exact ⟨h3 (mem_Ico.2 g1), by omega⟩
        · rintro ⟨g1, g2⟩
          by_cases g3 : x < 2 * k + 2
          · exact Or.inr (by omega)
          · exact Or.inl ⟨g1, by omega⟩
      have e3 : (D ∩ Ico 0 (2 * k) ∪ N) ∪ (D ∩ Ico (2 * k + 2) m ∪ N) = D := by
        rw [e1, e2]
        ext x
        simp only [mem_union, mem_inter, mem_Ico]
        constructor
        · rintro (⟨g1, -⟩ | ⟨g1, -⟩) <;> exact g1
        · intro g1
          have := hDm x g1
          by_cases g3 : x < 2 * k
          · exact Or.inl ⟨g1, by omega⟩
          · exact Or.inr ⟨g1, by omega⟩
      have c1 := dLR _ iL _ iR
      rw [e3] at c1
      have k1 : Cl T B (D ∩ Ico 0 (2 * k) ∪ N) := by rw [e1]; exact hC.inter clL
      have k2 : Cl T B (D ∩ Ico (2 * k + 2) m ∪ N) := by rw [e2]; exact hC.inter clR
      obtain ⟨a, ha⟩ := ev _ k1 (union_subset (sL _ iL) sN)
      obtain ⟨b, hb⟩ := ev _ k2 (union_subset (sR _ iR) sN)
      rw [dL _ iL] at ha
      rw [dR _ iR] at hb
      exact ⟨a - 1, b - 1, ⟨_, iL, k1, by omega⟩, ⟨_, iR, k2, by omega⟩, by omega⟩
    · left
      have h2 : 2 * k + 1 ∉ D := fun h2 => by
        have := hC.1 _ h2 h1; omega
      have h3 : ∀ x ∈ D, x < 2 * k ∨ 2 * k + 2 ≤ x := fun x hx => by
        by_contra h4
        rcases (show x = 2 * k ∨ x = 2 * k + 1 by omega) with rfl | rfl <;> contradiction
      have e1 : D ∩ Ico 0 (2 * k) = D ∩ Ico 0 (2 * k + 2) := by
        ext x
        simp only [mem_inter, mem_Ico]
        constructor
        · rintro ⟨g1, g2⟩; exact ⟨g1, by omega⟩
        · rintro ⟨g1, g2⟩; have := h3 x g1; exact ⟨g1, by omega⟩
      have e2 : D ∩ Ico (2 * k + 2) m = D ∩ Ico (2 * k) m := by
        ext x
        simp only [mem_inter, mem_Ico]
        constructor
        · rintro ⟨g1, g2⟩; exact ⟨g1, by omega⟩
        · rintro ⟨g1, g2⟩; have := h3 x g1; exact ⟨g1, by omega⟩
      have e3 : D ∩ Ico 0 (2 * k) ∪ D ∩ Ico (2 * k + 2) m = D := by
        ext x
        simp only [mem_union, mem_inter, mem_Ico]
        constructor
        · rintro (⟨g1, -⟩ | ⟨g1, -⟩) <;> exact g1
        · intro g1
          have := hDm x g1
          have := h3 x g1
          by_cases g3 : x < 2 * k
          · exact Or.inl ⟨g1, by omega⟩
          · exact Or.inr ⟨g1, by omega⟩
      have c1 := card_union_of_disjoint (s := D ∩ Ico 0 (2 * k)) (t := D ∩ Ico (2 * k + 2) m) (by
        rw [disjoint_left]; intro x g1 g2
        have := mem_Ico.1 (iL g1); have := mem_Ico.1 (iR g2); omega)
      rw [e3] at c1
      have k1 : Cl T B (D ∩ Ico 0 (2 * k)) := by rw [e1]; exact hC.inter clL
      have k2 : Cl T B (D ∩ Ico (2 * k + 2) m) := by rw [e2]; exact hC.inter clR
      obtain ⟨a, ha⟩ := ev _ k1 (sL _ iL)
      obtain ⟨b, hb⟩ := ev _ k2 (sR _ iR)
      exact ⟨a, b, ⟨_, iL, k1, ha⟩, ⟨_, iR, k2, hb⟩, by omega⟩

/-- **The implication (i) ⇒ (v) of Conjecture 6.6 of Elizalde and Rubey.** If (bottom, left) and
(bottom, top) have the same joint distribution, then `T = (NE)^n` or `B = (EN)^n`. -/
theorem equi_staircase_all {m : ℕ} (hR : Region m T B) (hE : Equi m T B) :
    ∃ n, m = 2 * n ∧ (T = evens n ∨ B = odds n) := equi_staircase touchLemma hR hE

end Contacts
