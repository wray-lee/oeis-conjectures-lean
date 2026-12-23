import Proofs.LehmerEdge_Row
import Proofs.LehmerChar_LowK

/-!
A finite search over the first letters, the last letter and the first mask bits
that excludes homomesy for given `k`, `m`, last mask bit and number of free gaps.
-/

namespace LehmerHomomesy

open Finset

def allB : ℕ → List Bool → (List Bool → Bool) → Bool
  | 0, bs, f => f bs
  | c + 1, bs, f => allB c (bs ++ [true]) f && allB c (bs ++ [false]) f

def allV (k : ℕ) : ℕ → List ℕ → (List ℕ → Bool) → Bool
  | 0, vs, f => f vs
  | c + 1, vs, f => allLt k fun v => vs.contains v || allV k c (vs ++ [v]) f

/-- Prefixes that cannot occur, or whose last four letters are adjacent. -/
def skip (k Z : ℕ) (y : Bool) (u p : ℕ) (bs : List Bool) (vs : List ℕ) : Bool :=
  Nat.blt Z (zb bs p) || Nat.blt (k - 2 - p) (Z - zb bs p) || (y && vs.contains u) ||
    (Z == zb bs p && ((Nat.ble p (k - 4) || bs.getD (k - 4) false) &&
      (Nat.ble p (k - 3) || bs.getD (k - 3) false)))

/-- Try the windows starting at `p`, `p + 2`, … . Prefixes with `acc` are
accepted without a nonzero window sum. -/
def stageA (acc : List Bool → List ℕ → Bool) (k m Z : ℕ) (y : Bool) (e : ℤ) (u : ℕ) :
    ℕ → ℕ → List Bool → List ℕ → Bool
  | 0, _, _, _ => false
  | s + 1, p, bs, vs => Nat.ble p (k - 2) && Nat.ble (p + 4) (k + m) &&
      (skip k Z y u p bs vs || !(edgeZ k p (k + m - p) m bs Z y e u vs == 0) || (acc bs vs ||
        (Nat.ble (p + 2) (k - 2) &&
          allB 2 bs fun bs' => allV k 2 vs fun vs' => stageA acc k m Z y e u s (p + 2) bs' vs')))

/-- The search without exceptions. -/
def stageOK (k m Z : ℕ) (y : Bool) (e : ℤ) (u : ℕ) : ℕ → ℕ → List Bool → List ℕ → Bool :=
  stageA (fun _ _ => false) k m Z y e u

/-- The complete search. -/
def edgeOK (k m : ℕ) (y : Bool) (Z : ℕ) : Bool :=
  allB ((k + m) % 2) [] fun bs => allV k ((k + m) % 2 + 1) [] fun vs =>
    if y then allLt k fun u =>
      (u == 0 || stageOK k m Z y 1 u 3 ((k + m) % 2) bs vs) &&
        (u == k - 1 || stageOK k m Z y (-1) u 3 ((k + m) % 2) bs vs)
    else stageOK k m Z y 1 0 3 ((k + m) % 2) bs vs

/-- The part of the search with a prescribed first letter. -/
def edgeOK1 (k m : ℕ) (y : Bool) (Z v : ℕ) : Bool :=
  allB ((k + m) % 2) [] fun bs => allV k ((k + m) % 2) [v] fun vs =>
    if y then allLt k fun u =>
      (u == 0 || stageOK k m Z y 1 u 3 ((k + m) % 2) bs vs) &&
        (u == k - 1 || stageOK k m Z y (-1) u 3 ((k + m) % 2) bs vs)
    else stageOK k m Z y 1 0 3 ((k + m) % 2) bs vs

theorem allLt_of_forall {f : ℕ → Bool} : ∀ {N : ℕ}, (∀ i < N, f i = true) → allLt N f = true
  | 0, _ => rfl
  | N + 1, h => by
    simp only [allLt, Bool.and_eq_true]
    first
      | exact ⟨allLt_of_forall fun i hi => h i (by omega), h N (by omega)⟩
      | exact ⟨h N (by omega), allLt_of_forall fun i hi => h i (by omega)⟩

theorem allB_mono {f g : List Bool → Bool} : ∀ (c : ℕ) (bs : List Bool),
    (∀ l, f l = true → g l = true) → allB c bs f = true → allB c bs g = true
  | 0, _, h, hf => h _ hf
  | c + 1, bs, h, hf => by
    rw [allB, Bool.and_eq_true] at hf ⊢
    exact ⟨allB_mono c _ h hf.1, allB_mono c _ h hf.2⟩

theorem allB_forall {f : ℕ → List Bool → Bool} {N : ℕ} : ∀ (c : ℕ) (bs : List Bool),
    (∀ v < N, allB c bs (f v) = true) → allB c bs (fun l => allLt N fun v => f v l) = true
  | 0, _, h => allLt_of_forall h
  | c + 1, bs, h => by
    simp only [allB, Bool.and_eq_true] at h ⊢
    exact ⟨allB_forall c _ fun v hv => (h v hv).1, allB_forall c _ fun v hv => (h v hv).2⟩

theorem edgeOK_of_forall {k m Z : ℕ} {y : Bool} (h : ∀ v < k, edgeOK1 k m y Z v = true) :
    edgeOK k m y Z = true := by
  refine allB_mono _ _ (fun bs hbs => ?_) (allB_forall _ _ h)
  refine allLt_of_forall fun v hv => ?_
  have := allLt_apply hbs v hv
  simpa using this

theorem allB_apply {m : ℕ → Bool} {f : List Bool → Bool} : ∀ (c : ℕ) (bs : List Bool),
    allB c bs f = true → (∀ i < bs.length, bs.getD i false = m i) →
    ∃ bs', f bs' = true ∧ bs'.length = bs.length + c ∧ ∀ i < bs'.length, bs'.getD i false = m i
  | 0, bs, h, hb => ⟨bs, h, rfl, hb⟩
  | c + 1, bs, h, hb => by
    rw [allB, Bool.and_eq_true] at h
    have h1 : allB c (bs ++ [m bs.length]) f = true := by
      cases m bs.length with
      | false => exact h.2
      | true => exact h.1
    obtain ⟨bs', h2, h3, h4⟩ := allB_apply (m := m) c _ h1 (by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i bs.length with hl | hl
      · rw [List.getD_append _ _ _ _ hl]; exact hb i hl
      · obtain rfl : i = bs.length := by omega
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl)
    refine ⟨bs', h2, ?_, h4⟩
    rw [h3, List.length_append, List.length_singleton]
    omega

theorem allV_apply {k : ℕ} {v : ℕ → ℕ} (hk : ∀ i < k, v i < k)
    (hinj : ∀ i < k, ∀ j < k, v i = v j → i = j) {f : List ℕ → Bool} :
    ∀ (c : ℕ) (vs : List ℕ), vs.length + c ≤ k → allV k c vs f = true →
      (∀ i < vs.length, vs.getD i 0 = v i) →
      ∃ vs', f vs' = true ∧ vs'.length = vs.length + c ∧ ∀ i < vs'.length, vs'.getD i 0 = v i
  | 0, vs, _, h, hb => ⟨vs, h, rfl, hb⟩
  | c + 1, vs, hle, h, hb => by
    have h1 := allLt_apply (show allLt k _ = true from h) (v vs.length) (hk _ (by omega))
    rw [Bool.or_eq_true] at h1
    have h2 : ¬ vs.contains (v vs.length) = true := by
      intro hc
      rw [List.contains_iff_mem] at hc
      obtain ⟨i, hi, hv⟩ := List.getElem_of_mem hc
      have h3 := hb i hi
      rw [List.getD_eq_getElem _ _ hi, hv] at h3
      have := hinj _ (by omega) _ (by omega) h3
      omega
    obtain ⟨vs', h3, h4, h5⟩ := allV_apply (v := v) hk hinj c _ (by
      rw [List.length_append, List.length_singleton]; omega) (h1.resolve_left h2) (by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i vs.length with hl | hl
      · rw [List.getD_append _ _ _ _ hl]; exact hb i hl
      · obtain rfl : i = vs.length := by omega
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl)
    refine ⟨vs', h3, ?_, h5⟩
    rw [h4, List.length_append, List.length_singleton]
    omega

theorem edgeZ_sign (k p D M : ℕ) (bs : List Bool) (Z : ℕ) (e : ℤ) (u : ℕ) (vs : List ℕ) :
    edgeZ k p D M bs Z false e u vs = e * edgeZ k p D M bs Z false 1 0 vs := by
  unfold edgeZ
  simp only [sumLt_eq, Bool.false_eq_true, if_false, sum_range_one]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold termZ VZ
  simp only [sumLt_eq, if_true, mul_sum, mul_add]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

section

variable {K m : ℕ} (hK : 2 ≤ K) (hm : 1 ≤ m) (pat : Equiv.Perm (Fin (K + 2)))
  (adj : Fin (K + 2 - 1) → Bool)
  (h4 : ¬ (maskOf adj (K - 2) = true ∧ maskOf adj (K - 1) = true))
  (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin (K + 2 + m)) => (occGen pat adj σ : ℤ)))

include hK in
theorem letter_facts : (∀ i < K + 2, letter pat i < K + 2) ∧
    ∀ i < K + 2, ∀ j < K + 2, letter pat i = letter pat j → i = j := by
  refine ⟨fun i hi => by rw [letter_eq pat hi]; exact (pat _).2, fun i hi j hj h => ?_⟩
  rw [letter_eq pat hi, letter_eq pat hj] at h
  exact congrArg Fin.val (pat.injective (Fin.ext h))

include hK hm h4 hhom in
theorem stageA_true {acc : List Bool → List ℕ → Bool} {e : ℤ} {u : ℕ}
    (hu : maskOf adj K = true → u = letter pat (K + 1))
    (he : ∀ p D bs vs, edgeZ (K + 2) p D m bs (zc (maskOf adj) K) (maskOf adj K)
      (sg (letter pat (K + 1) < letter pat K)) (letter pat (K + 1)) vs = 0 →
      edgeZ (K + 2) p D m bs (zc (maskOf adj) K) (maskOf adj K) e u vs = 0) :
    ∀ (s p : ℕ) (bs : List Bool) (vs : List ℕ), (K + 2 + m - p) % 2 = 0 → bs.length = p →
      (∀ i < bs.length, bs.getD i false = maskOf adj i) → vs.length = p + 1 →
      (∀ i < vs.length, vs.getD i 0 = letter pat i) →
      stageA acc (K + 2) m (zc (maskOf adj) K) (maskOf adj K) e u s p bs vs = true →
      ∃ bs' vs', acc bs' vs' = true ∧ (∀ i < bs'.length, bs'.getD i false = maskOf adj i) ∧
        ∀ i < vs'.length, vs'.getD i 0 = letter pat i := by
  obtain ⟨hlt, hinj⟩ := letter_facts hK pat
  intro s
  induction s with
  | zero => intro p bs vs _ _ _ _ _ h; exact absurd h (by simp [stageA])
  | succ s ih =>
    intro p bs vs hpar hbl hbs hvl hvs hne
    rw [stageA] at hne
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hne
    obtain ⟨⟨hp1, hp2⟩, hne⟩ := hne
    have hpK : p ≤ K := by simpa using Nat.le_of_ble_eq_true hp1
    have hp4 := Nat.le_of_ble_eq_true hp2
    have hz := he p (K + 2 + m - p) bs vs (edgeZ_eq_zero (Nat.even_iff.2 hpar) (by omega) hK
      (by omega) rfl hm hpK pat adj hhom bs vs hbl (fun i hi => hbs i (by omega))
      fun i hi => hvs i (by omega))
    have hzb : zb bs p = zc (maskOf adj) p := zb_eq bs _ p (by omega) hbs
    rcases hne with (hne | hne) | hne | hne
    · -- the prefix is admissible
      exfalso
      unfold skip at hne
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hne
      have hadd : zc (maskOf adj) K = zc (maskOf adj) p + zc (fun i => maskOf adj (i + p)) (K - p) := by
        have := zc_tail (maskOf adj) hpK
        have hle : zc (maskOf adj) p ≤ zc (maskOf adj) K :=
          sum_le_sum_of_subset (range_subset_range.2 hpK)
        omega
      rcases hne with ((h | h) | ⟨hy, h⟩) | ⟨h, h1, h2⟩
      · have := Nat.le_of_ble_eq_true h
        omega
      · have h' := Nat.le_of_ble_eq_true h
        have hle : zc (fun i => maskOf adj (i + p)) (K - p) ≤ K - p := by
          unfold zc
          refine (sum_le_card_nsmul _ _ 1 fun i _ => by split_ifs <;> omega).trans ?_
          simp
        omega
      · rw [List.contains_iff_mem, hu hy] at h
        obtain ⟨i, hi, hv⟩ := List.getElem_of_mem h
        have h3 := hvs i hi
        rw [List.getD_eq_getElem _ _ hi, hv] at h3
        have := hinj _ (by omega) _ (by omega) h3
        omega
      · -- no free gap after the prefix
        have hzero : zc (fun i => maskOf adj (i + p)) (K - p) = 0 := by omega
        have hrest : ∀ i, p ≤ i → i < K → maskOf adj i = true := by
          intro i hi hiK
          have := (sum_eq_zero_iff.1 hzero) (i - p) (mem_range.2 (by omega))
          simp only [Nat.sub_add_cancel hi] at this
          by_contra hc
          rw [if_neg hc] at this
          omega
        refine h4 ⟨?_, ?_⟩
        · rcases h1 with h1 | h1
          · exact hrest _ (Nat.le_of_ble_eq_true h1) (by omega)
          · rcases Nat.lt_or_ge (K - 2) p with hl | hl
            · rw [← hbs (K - 2) (by omega)]; exact h1
            · exact hrest _ hl (by omega)
        · rcases h2 with h2 | h2
          · exact hrest _ (Nat.le_of_ble_eq_true h2) (by omega)
          · rcases Nat.lt_or_ge (K - 1) p with hl | hl
            · rw [← hbs (K - 1) (by omega)]; exact h2
            · exact hrest _ hl (by omega)
    · rw [hz] at hne
      exact absurd hne (by decide)
    · exact ⟨bs, vs, hne, hbs, hvs⟩
    · have hpk := Nat.le_of_ble_eq_true hne.1
      obtain ⟨bs', h1, h2, h3⟩ := allB_apply (m := maskOf adj) 2 bs hne.2 hbs
      obtain ⟨vs', h5, h6, h7⟩ := allV_apply hlt hinj 2 vs (by omega) h1 hvs
      exact ih (p + 2) bs' vs' (by omega) (by omega) h3 (by omega) h7 h5

include hK hm h4 hhom in
theorem stageOK_false {e : ℤ} {u : ℕ}
    (hu : maskOf adj K = true → u = letter pat (K + 1))
    (he : ∀ p D bs vs, edgeZ (K + 2) p D m bs (zc (maskOf adj) K) (maskOf adj K)
      (sg (letter pat (K + 1) < letter pat K)) (letter pat (K + 1)) vs = 0 →
      edgeZ (K + 2) p D m bs (zc (maskOf adj) K) (maskOf adj K) e u vs = 0)
    (s p : ℕ) (bs : List Bool) (vs : List ℕ) (hpar : (K + 2 + m - p) % 2 = 0)
    (hbl : bs.length = p) (hbs : ∀ i < bs.length, bs.getD i false = maskOf adj i)
    (hvl : vs.length = p + 1) (hvs : ∀ i < vs.length, vs.getD i 0 = letter pat i) :
    stageOK (K + 2) m (zc (maskOf adj) K) (maskOf adj K) e u s p bs vs = false := by
  by_contra hne
  rw [Bool.not_eq_false, stageOK] at hne
  obtain ⟨_, _, h, _⟩ := stageA_true hK hm pat adj h4 hhom hu he s p bs vs hpar hbl hbs hvl hvs hne
  exact Bool.false_ne_true h

include hK hm h4 hhom in
/-- The search fails for a homomesic pattern. -/
theorem edgeOK_false : edgeOK (K + 2) m (maskOf adj K) (zc (maskOf adj) K) = false := by
  obtain ⟨hlt, hinj⟩ := letter_facts hK pat
  by_contra hne
  rw [Bool.not_eq_false, edgeOK] at hne
  set p := (K + 2 + m) % 2 with hp
  obtain ⟨bs, h1, h2, h3⟩ := allB_apply (m := maskOf adj) p [] hne (by simp)
  obtain ⟨vs, h5, h6, h7⟩ := allV_apply hlt hinj (p + 1) [] (by simp only [List.length_nil]; omega)
    h1 (by simp)
  rw [List.length_nil, zero_add] at h2 h6
  have hne' : letter pat (K + 1) ≠ letter pat K := fun h => by
    have := hinj _ (by omega) _ (by omega) h
    omega
  have hpar : (K + 2 + m - p) % 2 = 0 := by omega
  cases hy : maskOf adj K with
  | true =>
    rw [hy, if_pos rfl] at h5
    have h8 := allLt_apply h5 (letter pat (K + 1)) (hlt _ (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h8
    have hs := fun e he => stageOK_false (e := e) (u := letter pat (K + 1)) hK hm pat adj h4 hhom
      (fun _ => rfl) he 3 p bs vs hpar h2 h3 h6 h7
    rw [hy] at hs
    have hu := hlt (K + 1) (by omega)
    have hu' := hlt K (by omega)
    by_cases hlast : letter pat (K + 1) < letter pat K
    · rw [sg_pos hlast] at hs
      have h9 := hs (-1) fun p D bs vs h => h
      rcases h8.2 with h | h
      · omega
      · rw [h9] at h; exact Bool.false_ne_true h
    · rw [sg_neg hlast] at hs
      have h9 := hs 1 fun p D bs vs h => h
      rcases h8.1 with h | h
      · omega
      · rw [h9] at h; exact Bool.false_ne_true h
  | false =>
    rw [hy, if_neg (by simp)] at h5
    have h9 := stageOK_false (e := 1) (u := 0) hK hm pat adj h4 hhom
      (fun h => absurd h (by rw [hy]; decide)) (by
        intro p D bs vs h
        rw [hy] at h ⊢
        rw [edgeZ_sign] at h
        refine (mul_eq_zero.1 h).resolve_left ?_
        by_cases hlast : letter pat (K + 1) < letter pat K
        · rw [sg_pos hlast]; decide
        · rw [sg_neg hlast]; decide) 3 p bs vs hpar h2 h3 h6 h7
    rw [hy, h5] at h9
    exact Bool.false_ne_true h9.symm

end

end LehmerHomomesy
