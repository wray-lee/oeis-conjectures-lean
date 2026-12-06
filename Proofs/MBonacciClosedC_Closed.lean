import Proofs.MBonacciClosedC_Lstar

/-!
# Prefix facts and closedness (module E)

Prefix facts about the infinite m-bonacci word (paper Lemma 1(b), 2(d)),
occurrence positions, and paper Lemma 6: the factors `U m j`
(`1 ≤ j ≤ m-1`) and `(h m t).reverse` (`t ≥ m`) are closed.
-/

namespace MBonacciCC

/-! ## Prefix facts -/

theorem h_last (hm : 2 ≤ m) : ∀ n, (h m n).getLast? = some (n % m)
  | 0 => by simp [h]
  | n + 1 => by
      have ih := h_last hm n
      obtain ⟨a, ha⟩ : ∃ a, h m n = a ++ [n % m] := by
        rcases List.eq_nil_or_concat (h m n) with h0 | ⟨a, b, hab⟩
        · rw [h0] at ih; simp at ih
        · rw [List.concat_eq_append] at hab
          rw [hab] at ih
          simp at ih
          exact ⟨a, by rw [hab, ih]⟩
      rw [show h m (n + 1) = subst m (h m n) from rfl, ha, subst_append, subst_cons, subst_nil,
        List.append_nil, List.getLast?_append, phi_last]
      rcases mod_succ_cases hm n with ⟨hlt, hmod⟩ | ⟨heq, hmod⟩
      · simp [hlt, hmod]
      · rw [if_neg (by omega), hmod]
        simp

theorem h_prefix_le (hm : 2 ≤ m) {a b : ℕ} (hab : a ≤ b) : h m a <+: h m b := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih => exact ih.trans (h_prefix hm b)

theorem h_length_succ (hm : 2 ≤ m) (n : ℕ) : (h m n).length + 1 ≤ (h m (n + 1)).length := by
  obtain ⟨t, ht⟩ : ∃ t, h m n = 0 :: t := by
    have := h_head m n
    cases hh : h m n with
    | nil => rw [hh] at this; simp at this
    | cons c t => rw [hh] at this; simp at this; exact ⟨t, by rw [this]⟩
  rw [show h m (n + 1) = subst m (h m n) from rfl, ht, subst_cons]
  have h0 : phi m 0 = [0, 1] := by simp [phi, show 1 < m by omega]
  rw [h0]
  have := subst_length_ge m t
  simp
  omega

theorem h_length_ge (hm : 2 ≤ m) : ∀ n, n + 1 ≤ (h m n).length
  | 0 => by simp [h]
  | n + 1 => le_trans (by have := h_length_ge hm n; omega) (h_length_succ hm n)

/-- `w` agrees with the infinite word `hw m`. -/
def Pre (m : ℕ) (w : List ℕ) : Prop := ∀ t (ht : t < w.length), hw m t = w[t]

theorem Pre_h (hm : 2 ≤ m) (N : ℕ) : Pre m (h m N) := by
  intro t ht
  unfold hw
  have hlt : t < (h m (t + 1)).length := by have := h_length_ge hm (t + 1); omega
  rw [show (h m (t + 1)).getD t 0 = (h m (t + 1))[t] by simp [hlt]]
  rcases Nat.le_total (t + 1) N with hle | hle
  · exact (h_prefix_le hm hle).getElem hlt
  · exact ((h_prefix_le hm hle).getElem ht).symm

theorem Pre_prefix {u w : List ℕ} (hw : Pre m w) (hu : u <+: w) : Pre m u := by
  intro t ht
  rw [hw t (lt_of_lt_of_le ht hu.length_le), hu.getElem ht]

theorem fac_of_Pre {w : List ℕ} (hw : Pre m w) {j L : ℕ} (hjL : j + L ≤ w.length) :
    fac m j L = (w.drop j).take L := by
  apply List.ext_getElem
  · simp [fac]; omega
  · intro t h1 h2
    simp only [fac, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    exact hw _ _

/-- Paper Lemma 2(d) setup: `U m n` is a proper prefix of some `h m N`. -/
theorem U_proper_prefix (hm : 2 ≤ m) : ∀ n, ∃ N c, U m n ++ [c] <+: h m N
  | 0 => ⟨0, 0, by simp [U, h]⟩
  | n + 1 => by
      obtain ⟨N, c, hc⟩ := U_proper_prefix hm n
      have h1 : U m (n + 1) <+: h m (N + 1) := by
        rw [U_subst hm n]
        have := subst_prefix m hc
        rw [subst_append, subst_cons, subst_nil, List.append_nil] at this
        obtain ⟨t, ht⟩ : ∃ t, phi m c = 0 :: t := by
          have := phi_head_zero m c
          cases hp : phi m c with
          | nil => rw [hp] at this; simp at this
          | cons d t => rw [hp] at this; simp at this; exact ⟨t, by rw [this]⟩
        rw [ht] at this
        show _ <+: subst m (h m N)
        exact List.IsPrefix.trans ⟨t, by simp⟩ this
      obtain ⟨r, hr⟩ := h1.trans (h_prefix hm (N + 1))
      have hlen : (U m (n + 1)).length < (h m (N + 1 + 1)).length := by
        have h2 := h1.length_le; have h3 := h_length_succ hm (N + 1); omega
      cases r with
      | nil => rw [← hr] at hlen; simp at hlen
      | cons c' r => exact ⟨N + 1 + 1, c', ⟨r, by rw [← hr]; simp⟩⟩

theorem Pre_U (hm : 2 ≤ m) (n : ℕ) : Pre m (U m n) := by
  obtain ⟨N, c, hc⟩ := U_proper_prefix hm n
  exact Pre_prefix (Pre_h hm N) ((List.prefix_append _ _).trans hc)

/-- Paper Lemma 2(d): `U m n ++ [n % m]` is a prefix of `U m (n+1)`. -/
theorem U_next (hm : 2 ≤ m) (n : ℕ) : U m n ++ [n % m] <+: U m (n + 1) := by
  rw [U_succ_rev hm n]
  obtain ⟨a, ha⟩ : ∃ a, h m n = a ++ [n % m] := by
    have ih := h_last hm n
    rcases List.eq_nil_or_concat (h m n) with h0 | ⟨a, b, hab⟩
    · rw [h0] at ih; simp at ih
    · rw [List.concat_eq_append] at hab
      rw [hab] at ih
      simp at ih
      exact ⟨a, by rw [hab, ih]⟩
  rw [ha]
  exact ⟨a.reverse, by simp⟩

theorem Pre_U_next (hm : 2 ≤ m) (n : ℕ) : Pre m (U m n ++ [n % m]) :=
  Pre_prefix (Pre_U hm (n + 1)) (U_next hm n)

/-- `U m (m + k) = h m (m + k) ++ U m k` (paper Lemma 1(a), big indices). -/
theorem h_U (hm : 2 ≤ m) : ∀ k, h m (m + k) ++ U m k = U m (m + k)
  | 0 => by
      have hm1 : m - 1 + 1 = m := by omega
      simp only [Nat.add_zero]
      rw [show h m m = h m (m - 1 + 1) by rw [hm1]]
      rw [show h m (m - 1 + 1) = subst m (h m (m - 1)) from rfl, h_eq_U_singleton hm (le_refl _),
        subst_append, show subst m [m - 1] = phi m (m - 1) by simp [subst],
        show U m 0 = [] from rfl, List.append_nil]
      have hp : phi m (m - 1) = [0] := by simp [phi]; omega
      rw [hp, ← U_subst hm (m - 1), hm1]
  | k + 1 => by
      have ih := h_U hm k
      rw [show m + (k + 1) = (m + k) + 1 by omega, U_subst hm (m + k), ← ih, U_subst hm k,
        show h m (m + k + 1) = subst m (h m (m + k)) from rfl, subst_append, List.append_assoc]


/-! ## Occurrences and closed words -/

def Occ (x w : List ℕ) (q : ℕ) : Prop := ∃ s r, s.length = q ∧ w = s ++ x ++ r

theorem occ_cond_iff (x w : List ℕ) (q : ℕ) :
    ((w.drop q).take x.length = x ∧ x.length + q ≤ w.length) ↔ Occ x w q := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨w.take q, (w.drop q).drop x.length, by simp; omega, ?_⟩
    have e1 := List.take_append_drop q w
    have e2 := List.take_append_drop x.length (w.drop q)
    rw [h1] at e2
    rw [List.append_assoc, e2, e1]
  · rintro ⟨s, r, rfl, rfl⟩
    refine ⟨by simp [List.append_assoc], by simp; omega⟩

theorem filter_range_two (p : ℕ → Bool) {a b : ℕ} (hab : a < b) (hp : ∀ q, p q = true ↔ q = a ∨ q = b) :
    ∀ N, ((List.range N).filter p).length = (if a < N then 1 else 0) + (if b < N then 1 else 0) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hN : p N = true
    · rw [List.filter_cons_of_pos hN]
      have := (hp N).1 hN
      simp only [List.filter_nil, List.length_singleton]
      by_cases h1 : a < N <;> by_cases h2 : b < N <;> by_cases h3 : a < N + 1 <;>
        by_cases h4 : b < N + 1 <;> simp only [h1, h2, h3, h4, ↓reduceIte] <;> omega
    · rw [List.filter_cons_of_neg hN]
      have : ¬ (N = a ∨ N = b) := fun h => hN ((hp N).2 h)
      simp only [List.filter_nil, List.length_nil]
      by_cases h1 : a < N <;> by_cases h2 : b < N <;> by_cases h3 : a < N + 1 <;>
        by_cases h4 : b < N + 1 <;> simp only [h1, h2, h3, h4, ↓reduceIte] <;> omega

theorem occ_eq_two {x w : List ℕ} {a b : ℕ} (hab : a < b) (hb : b ≤ w.length)
    (hP : ∀ q, Occ x w q ↔ q = a ∨ q = b) : occ x w = 2 := by
  unfold occ
  rw [filter_range_two _ hab (fun q => by simp only [decide_eq_true_eq]; rw [occ_cond_iff]; exact hP q)]
  simp [show a < w.length + 1 by omega, show b < w.length + 1 by omega]

theorem closed_of_border {x w : List ℕ} (hx : x ≠ []) (hp : x <+: w) (hs : x <:+ w)
    (hlt : x.length < w.length) (hocc : ∀ q, Occ x w q → q = 0 ∨ q = w.length - x.length) :
    IsClosed w := by
  right
  have hx0 : 0 < x.length := List.length_pos_of_ne_nil hx
  refine ⟨x, hx, hp, hs, occ_eq_two (a := 0) (b := w.length - x.length) (by omega) (by omega) ?_⟩
  intro q
  constructor
  · exact hocc q
  · rintro (rfl | rfl)
    · obtain ⟨r, hr⟩ := hp
      exact ⟨[], r, rfl, by rw [← hr]; simp⟩
    · obtain ⟨s, hs'⟩ := hs
      exact ⟨s, [], by rw [← hs']; simp, by rw [← hs']; simp⟩

theorem occ_getElem? {x w s r : List ℕ} (hw : w = s ++ x ++ r) {j : ℕ} (hj : j < x.length) :
    w[s.length + j]? = x[j]? := by
  subst hw
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

theorem Occ_reverse {x w : List ℕ} {q : ℕ} (h : Occ x.reverse w.reverse q) :
    Occ x w (w.length - x.length - q) ∧ q ≤ w.length - x.length := by
  obtain ⟨s, r, hs, hw⟩ := h
  have hw' : w = r.reverse ++ x ++ s.reverse := by
    have := congrArg List.reverse hw
    simpa using this
  have hl : w.length = q + x.length + r.length := by rw [hw']; simp; omega
  exact ⟨⟨r.reverse, s.reverse, by simp; omega, hw'⟩, by omega⟩

theorem closed_rev_of_border {x w : List ℕ} (hx : x ≠ []) (hp : x <+: w) (hs : x <:+ w)
    (hlt : x.length < w.length) (hocc : ∀ q, Occ x w q → q = 0 ∨ q = w.length - x.length) :
    IsClosed w.reverse := by
  apply closed_of_border (x := x.reverse) (by simpa using hx)
    (List.reverse_prefix.2 hs) (List.reverse_suffix.2 hp) (by simpa using hlt)
  intro q hq
  obtain ⟨ho, hle⟩ := Occ_reverse hq
  have := hocc _ ho
  simp only [List.length_reverse]
  omega

/-- Paper Lemma 6(a). -/
theorem closed_U (hm : 3 ≤ m) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ m - 1) : IsClosed (U m j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left; simp [U, h]
  have hw := U_mid (m := m) (by omega) (show n ≤ m - 1 by omega)
  have hne : U m n ≠ [] := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    change h m k ++ U m k ≠ []
    intro h0
    have := h_head m k
    rw [List.append_eq_nil_iff] at h0
    rw [h0.1] at this
    simp at this
  apply closed_of_border (x := U m n) hne ⟨[n] ++ U m n, by rw [hw, List.append_assoc]⟩
    ⟨U m n ++ [n], by rw [hw]⟩ (by rw [hw]; simp only [List.length_append, List.length_singleton]; omega)
  rintro q ⟨s, r, hs, hwr⟩
  rcases Nat.eq_zero_or_pos q with hq | hq
  · exact Or.inl hq
  have hlen := congrArg List.length hwr
  have hlen2 := congrArg List.length hw
  simp at hlen hlen2
  by_cases hqS : q ≤ (U m n).length
  · exfalso
    have h1 := occ_getElem? hwr (j := (U m n).length - q) (by omega)
    rw [hs, show q + ((U m n).length - q) = (U m n).length by omega, hw] at h1
    rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self] at h1
    simp at h1
    have hmem : n ∈ U m n := by
      first
        | exact List.mem_of_getElem? h1
        | exact List.mem_of_getElem? h1.symm
    have := U_le_small (m := m) (n := n) (by omega) n hmem
    omega
  · right; omega


/-! ## Positional desubstitution and C* -/

theorem desubst_pos (m : ℕ) (w y s t : List ℕ) (hm : 2 ≤ m) (hy : ∀ a ∈ y, a < m)
    (hw : ∀ a ∈ w, a < m) (ht : s ++ (subst m y ++ [0]) ++ t = subst m w ++ [0]) :
    ∃ i ≤ w.length, s = subst m (w.take i) ∧ Occ y w i := by
  have hcnt := congrArg (fun l : List ℕ => l.count 0) ht
  rw [List.count_append, List.count_append, List.count_append,
      count_zero_subst_w, count_zero_append_singleton] at hcnt
  simp at hcnt
  have hstartZero : (subst m w ++ [0])[s.length]? = some 0 := by rw [← ht]; exact startZero m s y t
  have hendZero : (subst m w ++ [0])[s.length + (subst m y).length]? = some 0 := by rw [← ht]; exact endZero m s y t
  have hstart_lt : s.length < (subst m w ++ [0]).length := (List.getElem?_eq_some_iff.mp hstartZero).1
  have hend_lt : s.length + (subst m y).length < (subst m w ++ [0]).length := (List.getElem?_eq_some_iff.mp hendZero).1
  obtain ⟨i, hi, hposi⟩ := zero_positions m w hstart_lt hstartZero
  obtain ⟨j, hj, hposj⟩ := zero_positions m w hend_lt hendZero
  have hstartCnt : ((subst m w ++ [0]).take s.length).count 0 = i := prefix_count_pos_ext m w hi hposi
  have hendCnt : ((subst m w ++ [0]).take (s.length + (subst m y).length)).count 0 = j := prefix_count_pos_ext m w hj hposj
  rw [← ht] at hendCnt
  have hle : s.length + (subst m y).length ≤ (s ++ (subst m y ++ [0])).length := by simp
  rw [List.take_append_of_le_length hle] at hendCnt
  rw [List.take_append] at hendCnt
  have hstartCnt' : s.count 0 = i := by
    rw [← ht] at hstartCnt
    rw [show List.take s.length (s ++ (subst m y ++ [0]) ++ t) = s by simp] at hstartCnt
    exact hstartCnt
  rw [show List.take (s.length + (subst m y).length) s = s by rw [List.take_of_length_le]; simp] at hendCnt
  rw [List.count_append] at hendCnt
  rw [hstartCnt'] at hendCnt
  have hsub : s.length + (subst m y).length - s.length = (subst m y).length := Nat.add_sub_cancel_left _ _
  rw [hsub] at hendCnt
  rw [List.take_append_of_le_length (le_refl (subst m y).length)] at hendCnt
  rw [List.take_length] at hendCnt
  rw [count_zero_subst_w] at hendCnt
  have hij : i + y.length = j := by omega
  have hy_le_drop : y.length ≤ (w.drop i).length := by rw [List.length_drop]; omega
  have htake_i : subst m (w.take i) = s := by
    rw [← subst_take_pos m w i hi]
    change List.take (pos m w i) (subst m w) = s
    rw [← hposi]
    have hle_i : s.length ≤ (subst m w).length := by have := hstart_lt; simp at this; omega
    rw [← List.take_append_of_le_length hle_i]
    rw [← ht]
    simp
  have htake_j : subst m (w.take j) = s ++ subst m y := by
    rw [← subst_take_pos m w j hj]
    change List.take (pos m w j) (subst m w) = s ++ subst m y
    rw [← hposj]
    have hle_j : s.length + (subst m y).length ≤ (subst m w).length := by have := hend_lt; simp at this; omega
    rw [← List.take_append_of_le_length hle_j]
    rw [← ht]
    rw [List.take_append_of_le_length (by simp)]
    rw [List.take_length_add_append]
    rw [List.take_append_of_le_length (le_refl (subst m y).length)]
    rw [List.take_length]
  have hprefix : w.take j = w.take i ++ (w.drop i).take y.length := by
    calc
      w.take j = w.take (i + y.length) := by rw [hij]
      _ = (w.take i ++ w.drop i).take (i + y.length) := by rw [List.take_append_drop]
      _ = (w.take i ++ w.drop i).take ((w.take i).length + y.length) := by rw [List.length_take_of_le hi]
      _ = w.take i ++ (w.drop i).take y.length := by rw [List.take_length_add_append]
  have hz : subst m ((w.drop i).take y.length) = subst m y := by
    have htmp := htake_j
    rw [hprefix, subst_append, htake_i] at htmp
    exact List.append_cancel_left htmp
  have hinj : (w.drop i).take y.length = y :=
    subst_injective hm (fun a ha => hw a (List.mem_of_mem_drop (List.mem_of_mem_take ha))) hy hz
  refine ⟨i, hi, htake_i.symm, (occ_cond_iff y w i).1 ⟨hinj, ?_⟩⟩
  rw [List.length_drop] at hy_le_drop
  omega

theorem ext_right_pos {L s x r : List ℕ} (hL : List.IsChain (fun c d => c = 0 ∨ d = 0) L)
    (hl : L.getLast? = some 0) {d : ℕ} (hd : d ≠ 0) (hx : L = s ++ (x ++ [d]) ++ r) :
    ∃ r', L = s ++ (x ++ [d, 0]) ++ r' := by
  subst hx
  cases r with
  | nil =>
      simp at hl
      exact absurd hl hd
  | cons f r =>
      have hpair : [d, f] <:+: s ++ (x ++ [d]) ++ f :: r := ⟨s ++ x, r, by simp⟩
      rcases List.isChain_pair.1 (hL.infix hpair) with hd0 | hf
      · exact absurd hd0 hd
      · subst hf
        exact ⟨r, by simp⟩

theorem Occ_dropLast {x w : List ℕ} {q : ℕ} (h : Occ x w q) : Occ x.dropLast w q := by
  obtain ⟨s, r, hs, hw⟩ := h
  refine ⟨s, x.drop (x.length - 1) ++ r, hs, ?_⟩
  rw [hw, List.dropLast_eq_take]
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.take _ x), List.take_append_drop]

theorem dropLast_getElem? {x : List ℕ} {j : ℕ} (hj : j < x.length - 1) :
    x.dropLast[j]? = x[j]? := by
  rw [List.dropLast_eq_take]
  simp [List.getElem?_take, hj]

/-- `Y m k = x_{m+k}` of the paper: `x_m = u_m`, `x_{t+1} = φ(x_t)`. -/
def Y (m : ℕ) : ℕ → List ℕ
  | 0 => U m (m - 1)
  | k + 1 => subst m (Y m k)

theorem Cstar_base (hm : 3 ≤ m) :
    Y m 0 <+: h m (m + 0) ∧ Y m 0 <:+ h m (m + 0) ∧ 2 ≤ (Y m 0).length ∧
    (Y m 0).length < (h m (m + 0)).length ∧
    ∀ q, Occ (Y m 0).dropLast (h m (m + 0)) q →
      q = 0 ∨ q = (h m (m + 0)).length - (Y m 0).length := by
  have hY : Y m 0 = U m (m - 1) := rfl
  have hhm : h m (m + 0) = U m (m - 1) ++ [m - 1] ++ U m (m - 1) := by
    have h1 := h_U (m := m) (by omega) 0
    rw [show U m 0 = [] from rfl, List.append_nil] at h1
    rw [h1, show m + 0 = m - 1 + 1 by omega, U_mid (m := m) (by omega) (le_refl _)]
  have hx01 : [0, 1] <+: U m (m - 1) := by
    rw [show m - 1 = (m - 2) + 1 by omega]
    have e : h m 1 = [0, 1] := by simp [h, subst, phi, show 1 < m by omega]
    have := h_prefix_le (m := m) (by omega) (show 1 ≤ m - 2 by omega)
    rw [e] at this
    exact this.trans (List.prefix_append _ _)
  have hxm : ∀ a ∈ U m (m - 1), a + 1 ≤ m - 1 := U_le_small (m := m) (n := m - 1) le_rfl
  rw [hY, hhm]
  generalize U m (m - 1) = x at hx01 hxm ⊢
  have hx0 : x[0]? = some 0 := by obtain ⟨t, ht⟩ := hx01; rw [← ht]; simp
  have hx1 : x[1]? = some 1 := by obtain ⟨t, ht⟩ := hx01; rw [← ht]; simp
  have hS : 2 ≤ x.length := by have := hx01.length_le; simpa using this
  refine ⟨⟨[m - 1] ++ x, by simp⟩, ⟨x ++ [m - 1], by simp⟩, hS,
    by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
  rintro q ⟨s, r, hs, hw⟩
  have hlen := congrArg List.length hw
  simp at hlen
  have key : ∀ j, j < x.length - 1 → (x ++ [m - 1] ++ x)[q + j]? = x[j]? := by
    intro j hj
    rw [← hs, occ_getElem? hw (by simp; omega), dropLast_getElem? hj]
  have hleft : (x ++ [m - 1] ++ x)[1]? = x[1]? := by
    have := occ_getElem? (s := []) (x := x) (r := [m - 1] ++ x) (w := x ++ [m - 1] ++ x)
      (by simp) (j := 1) (by omega)
    simpa using this
  have hmid : (x ++ [m - 1] ++ x)[x.length]? = some (m - 1) := by
    have := occ_getElem? (s := x) (x := [m - 1]) (r := x) (w := x ++ [m - 1] ++ x)
      rfl (j := 0) (by simp)
    simpa using this
  have hright : (x ++ [m - 1] ++ x)[x.length + 1 + 1]? = x[1]? := by
    have := occ_getElem? (s := x ++ [m - 1]) (x := x) (r := []) (w := x ++ [m - 1] ++ x)
      (by simp) (j := 1) (by omega)
    simpa using this
  rcases (by omega : q = 0 ∨ q = 1 ∨ (2 ≤ q ∧ q ≤ x.length) ∨ q = x.length + 1 ∨
      q = x.length + 2) with h0 | h0 | h0 | h0 | h0
  · exact Or.inl h0
  · exfalso
    have k0 := key 0 (by omega)
    rw [show q + 0 = 1 by omega, hleft, hx1, hx0] at k0
    simp at k0
  · exfalso
    have k := key (x.length - q) (by omega)
    rw [show q + (x.length - q) = x.length by omega, hmid] at k
    have hmem : m - 1 ∈ x := List.mem_of_getElem? k.symm
    have := hxm _ hmem
    omega
  · right; simp; omega
  · exfalso
    have k0 := key 0 (by omega)
    rw [show q + 0 = x.length + 1 + 1 by omega, hright, hx1, hx0] at k0
    simp at k0

/-- Paper Lemma 6(b), claim C*(t) for t = m + k. -/
theorem Cstar (hm : 3 ≤ m) : ∀ k,
    Y m k <+: h m (m + k) ∧ Y m k <:+ h m (m + k) ∧ 2 ≤ (Y m k).length ∧
    (Y m k).length < (h m (m + k)).length ∧
    ∀ q, Occ (Y m k).dropLast (h m (m + k)) q →
      q = 0 ∨ q = (h m (m + k)).length - (Y m k).length
  | 0 => Cstar_base hm
  | k + 1 => by
      obtain ⟨hp, hs, h2, hlt, hocc⟩ := Cstar hm k
      have hY : Y m (k + 1) = subst m (Y m k) := rfl
      have hH' : h m (m + (k + 1)) = subst m (h m (m + k)) := rfl
      have hletH : ∀ a ∈ h m (m + k), a < m := h_lt (by omega) _
      have hnd := no_double_h (m := m) (by omega) (m + k)
      have hch := chain_subst0 m (h m (m + k))
      rw [hY, hH']
      generalize Y m k = X at *
      generalize h m (m + k) = H at *
      have hletX : ∀ a ∈ X, a < m := fun a ha => hletH a (hp.subset ha)
      obtain ⟨t0, ht0⟩ := hs
      refine ⟨subst_prefix m hp, ⟨subst m t0, by rw [← subst_append, ht0]⟩,
        le_trans h2 (subst_length_ge m X), ?_, ?_⟩
      · have ht0ne : t0 ≠ [] := by
          intro h0
          rw [h0, List.nil_append] at ht0
          rw [ht0] at hlt
          omega
        rw [← ht0, subst_append, List.length_append]
        have := subst_length_ge m t0
        have := List.length_pos_of_ne_nil ht0ne
        have := subst_length_ge m X
        omega
      · intro q hq
        obtain ⟨a, c, hac⟩ : ∃ a c, X = a ++ [c] := by
          rcases List.eq_nil_or_concat X with h0 | ⟨a, c, hac⟩
          · rw [h0] at h2; simp at h2
          · exact ⟨a, c, by simpa using hac⟩
        have hdl : X.dropLast = a := by rw [hac, List.dropLast_concat]
        have hc_lt : c < m := hletX c (by rw [hac]; simp)
        have ha_lt : ∀ x ∈ a, x < m := fun x hx =>
          hletX x (by rw [hac]; exact List.mem_append_left _ hx)
        have hsubX : subst m X = subst m a ++ phi m c := by
          rw [hac, subst_append, subst_cons, subst_nil, List.append_nil]
        obtain ⟨s, r, hsq, hHr⟩ := hq
        have hL : ∃ r', subst m H ++ [0] = s ++ (subst m a ++ [0]) ++ r' := by
          by_cases hc : c + 1 < m
          · have e : (subst m X).dropLast = subst m a ++ [0] := by
              rw [hsubX, show phi m c = [0, c + 1] by simp [phi, hc]]
              simp [List.dropLast_append_cons]
            rw [e] at hHr
            exact ⟨r ++ [0], by rw [hHr]; simp⟩
          · have hcm : c = m - 1 := by omega
            have e : (subst m X).dropLast = subst m a := by
              rw [hsubX, show phi m c = [0] by simp [phi, hc]]
              simp
            rw [e] at hHr
            have ha0 : a ≠ [] := by
              intro h0
              rw [h0] at hac
              rw [hac] at h2
              simp at h2
            obtain ⟨a', c', hac'⟩ : ∃ a' c', a = a' ++ [c'] := by
              rcases List.eq_nil_or_concat a with h0 | ⟨a', c', hac'⟩
              · exact absurd h0 ha0
              · exact ⟨a', c', by simpa using hac'⟩
            have hc'lt : c' < m := ha_lt c' (by rw [hac']; simp)
            have hc' : c' + 1 < m := by
              by_contra hcm'
              apply hnd
              refine ⟨t0 ++ a', [], ?_⟩
              rw [← ht0, hac, hac', hcm, show c' = m - 1 by omega]
              simp
            have hsa : subst m a = (subst m a' ++ [0]) ++ [c' + 1] := by
              rw [hac', subst_append, subst_cons, subst_nil, List.append_nil,
                show phi m c' = [0, c' + 1] by simp [phi, hc']]
              simp
            rw [hsa] at hHr
            obtain ⟨r', hr'⟩ := ext_right_pos hch (by simp) (show c' + 1 ≠ 0 by omega)
              (show subst m H ++ [0] = s ++ ((subst m a' ++ [0]) ++ [c' + 1]) ++ (r ++ [0]) by
                rw [hHr]; simp)
            exact ⟨r', by rw [hr', hsa]; simp⟩
        obtain ⟨r', hr'⟩ := hL
        obtain ⟨i, hi, hsi, hocci⟩ := desubst_pos m H a s r' (by omega) ha_lt hletH hr'.symm
        rw [← hdl] at hocci
        rcases hocc i hocci with h0 | h0
        · left
          rw [← hsq, hsi, h0]
          simp [subst_nil]
        · right
          have htake : H.take i = t0 := by rw [h0, ← ht0]; simp
          rw [← hsq, hsi, htake, ← ht0, subst_append, List.length_append]
          omega

/-- Paper Lemma 6(b): `h_t^R` is closed for `t ≥ m`. -/
theorem closed_h_rev (hm : 3 ≤ m) {t : ℕ} (ht : m ≤ t) : IsClosed (h m t).reverse := by
  obtain ⟨k, rfl⟩ : ∃ k, t = m + k := ⟨t - m, by omega⟩
  obtain ⟨hp, hs, h2, hlt, hocc⟩ := Cstar hm k
  apply closed_rev_of_border (x := Y m k) (by intro h0; rw [h0] at h2; simp at h2) hp hs hlt
  intro q hq
  exact hocc q (Occ_dropLast hq)

end MBonacciCC
