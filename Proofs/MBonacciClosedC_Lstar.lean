import Proofs.MBonacciClosedC_Desubst
import Mathlib.Data.List.Chain

/-!
# Desubstitution toolkit for paper Lemma 3 (module D)

Desubstitution machinery (zero counting at block boundaries, injectivity
of substitution) and paper Lemma 3 / Corollary 4: the word
`(k mod m) h_{k-1}^-` is not a factor of `u_{k+1} = U m k` (`Lstar`),
together with the full and reversed forms (`Lstar_full`, `Lstar_rev`).
-/

namespace MBonacciCC

theorem count_zero_subst_w (m : ℕ) : ∀ u : List ℕ, (subst m u).count 0 = u.length := by
  intro u
  induction u with
  | nil => simp [subst]
  | cons a ut ih => rw [subst_cons, List.count_append, ih, phi_count_zero]; simp [Nat.add_comm]

theorem count_zero_append_singleton (m : ℕ) (u : List ℕ) : (subst m u ++ [0]).count 0 = u.length + 1 := by
  rw [List.count_append, count_zero_subst_w]
  simp

theorem subst_take_pos (m : ℕ) : ∀ (w : List ℕ) (i : ℕ), i ≤ w.length →
    (subst m w).take (pos m w i) = subst m (w.take i) := by
  intro w
  induction w with
  | nil =>
      intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst i
      simp [pos, subst]
  | cons a wt ih =>
      intro i hi
      by_cases hi0 : i = 0
      · subst i
        simp [pos, subst]
      · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
        have hi' : i - 1 ≤ wt.length := by
          cases i with
          | zero => contradiction
          | succ i' => simpa using hi
        have hih := ih (i - 1) hi'
        have htake : (a :: wt).take i = a :: wt.take (i - 1) := by
          cases i with
          | zero => contradiction
          | succ i' => simp
        unfold pos
        rw [htake]
        rw [subst_cons]
        change (phi m a ++ subst m wt).take (phi m a ++ subst m (List.take (i - 1) wt)).length =
          phi m a ++ subst m (List.take (i - 1) wt)
        rw [List.take_append]
        simp only [List.length_append]
        rw [Nat.add_sub_cancel_left]
        rw [← hih]
        rw [List.take_of_length_le]
        · simp
        · rw [hih]
          simp

theorem subst_append_zero_head (m : ℕ) (y : List ℕ) : (subst m y ++ [0])[0]? = some 0 := by
  have h : (subst m y ++ [0]).head? = some 0 := by
    cases y with
    | nil => rfl
    | cons a yt => simp [subst, phi_head_zero]
  simpa [List.head?_eq_getElem?] using h

theorem startZero (m : ℕ) (s y t : List ℕ) : (s ++ (subst m y ++ [0]) ++ t)[s.length]? = some 0 := by
  rw [show s ++ (subst m y ++ [0]) ++ t = s ++ ((subst m y ++ [0]) ++ t) by simp [List.append_assoc]]
  rw [List.getElem?_append_right]
  · simp only [Nat.sub_self]
    have hz : ((subst m y ++ [0]) ++ t)[0]? = (subst m y ++ [0])[0]? := by
      rw [List.getElem?_append_left]; simp
    rw [hz]
    exact subst_append_zero_head m y
  · simp

theorem endZero (m : ℕ) (s y t : List ℕ) :
    (s ++ (subst m y ++ [0]) ++ t)[s.length + (subst m y).length]? = some 0 := by
  rw [show s ++ (subst m y ++ [0]) ++ t = s ++ ((subst m y ++ [0]) ++ t) by simp [List.append_assoc]]
  rw [List.getElem?_append_right]
  · simp only [Nat.add_sub_cancel_left]
    have hlt : (subst m y).length < (subst m y ++ [0]).length := by simp
    rw [List.getElem?_append_left hlt]
    simp
  · simp

theorem prefix_count_pos_ext (m : ℕ) (w : List ℕ) {q i : ℕ}
    (hi : i ≤ w.length) (hpos : q = pos m w i) :
    ((subst m w ++ [0]).take q).count 0 = i := by
  subst q
  rw [List.take_append_of_le_length]
  · rw [subst_take_pos m w i hi, count_zero_subst_w]
    exact List.length_take_of_le hi
  · change (subst m (List.take i w)).length ≤ (subst m w).length
    exact (List.IsPrefix.flatMap (List.take_prefix i w) (phi m)).length_le

theorem subst_injective (hm : 2 ≤ m) {u v : List ℕ}
    (hu : ∀ a ∈ u, a < m) (hv : ∀ a ∈ v, a < m)
    (h : subst m u = subst m v) : u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b vt =>
          simp [subst] at h
          have hbempty : phi m b = [] := h.1
          have hbl := phi_length_pos m b
          rw [hbempty] at hbl
          simp at hbl
  | cons a ut ih =>
      cases v with
      | nil =>
          simp [subst] at h
          have haempty : phi m a = [] := h.1
          have hal := phi_length_pos m a
          rw [haempty] at hal
          simp at hal
      | cons b vt =>
          have ha : a < m := hu a (by simp)
          have hb : b < m := hv b (by simp)
          simp only [subst_cons] at h
          have hab : a = b := by
            by_cases ha' : a + 1 < m
            · by_cases hb' : b + 1 < m
              · have hget : (phi m a ++ subst m ut)[1]? = (phi m b ++ subst m vt)[1]? := by rw [h]
                simp [phi, ha', hb'] at hget
                exact hget
              · have hget : (phi m b ++ subst m vt)[1]? = (phi m a ++ subst m ut)[1]? := by rw [h]
                simp [phi, ha', hb'] at hget
                rw [← List.head?_eq_getElem?] at hget
                have hvne : vt ≠ [] := by intro hv; subst vt; simp [subst] at hget
                rw [show (subst m vt).head? = some 0 by cases vt with | nil => contradiction | cons c ct => simp [subst, phi_head_zero]] at hget
                simp at hget
            · by_cases hb' : b + 1 < m
              · have hget : (phi m a ++ subst m ut)[1]? = (phi m b ++ subst m vt)[1]? := by rw [h]
                simp [phi, ha', hb'] at hget
                rw [← List.head?_eq_getElem?] at hget
                have hune : ut ≠ [] := by intro hu; subst ut; simp [subst] at hget
                rw [show (subst m ut).head? = some 0 by cases ut with | nil => contradiction | cons c ct => simp [subst, phi_head_zero]] at hget
                simp at hget
              · omega
          subst b
          have htail : subst m ut = subst m vt := by simpa using h
          have hut : ut = vt := ih (fun x hx => hu x (by simp [hx])) (fun x hx => hv x (by simp [hx])) htail
          rw [hut]

theorem desubst_infix_core (m : ℕ) (w y : List ℕ)
    (hm : 2 ≤ m) (hy : ∀ a ∈ y, a < m)
    (hw : ∀ a ∈ w, a < m)
    (h : subst m y ++ [0] <:+: subst m w ++ [0]) : y <:+: w := by
  rcases h with ⟨s,t,ht⟩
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
  refine ⟨w.take i, (List.drop i w).drop y.length, ?_⟩
  rw [show (List.drop i w).drop y.length = List.drop (i + y.length) w by rw [List.drop_drop]]
  have htail : List.take i w ++ (List.drop i w).take y.length ++ (List.drop i w).drop y.length = w := by
    rw [List.append_assoc]
    rw [List.take_append_drop y.length (List.drop i w)]
    rw [List.take_append_drop i w]
  simpa [List.drop_drop, hprefix, hinj, List.append_assoc] using htail

/-! ## Adjacent letters, extension of occurrences, and Lemma 3 -/

theorem chain_phi (m a : ℕ) : List.IsChain (fun c d => c = 0 ∨ d = 0) (phi m a) := by
  unfold phi
  split
  · exact List.IsChain.cons_cons (Or.inl rfl) (List.IsChain.singleton _)
  · exact List.IsChain.singleton _

theorem head_subst0 (m : ℕ) (w : List ℕ) : (subst m w ++ [0]).head? = some 0 := by
  cases w with
  | nil => rfl
  | cons b w =>
      rw [subst_cons, List.append_assoc]
      simp [List.head?_append, phi_head_zero]

/-- No two adjacent letters of `subst m w ++ [0]` are both nonzero. -/
theorem chain_subst0 (m : ℕ) : ∀ w : List ℕ,
    List.IsChain (fun c d => c = 0 ∨ d = 0) (subst m w ++ [0])
  | [] => by
      simp only [subst_nil, List.nil_append]
      exact List.IsChain.singleton 0
  | a :: w => by
      rw [subst_cons, List.append_assoc]
      refine List.IsChain.append (chain_phi m a) (chain_subst0 m w) ?_
      intro x _ y hy
      right
      rw [head_subst0] at hy
      simp at hy
      omega

theorem ext_left {L : List ℕ} (hL : List.IsChain (fun c d => c = 0 ∨ d = 0) L)
    (hh : L.head? = some 0) {c : ℕ} (hc : c ≠ 0) {x : List ℕ}
    (hx : c :: x <:+: L) : 0 :: c :: x <:+: L := by
  obtain ⟨s, t, rfl⟩ := hx
  rcases List.eq_nil_or_concat s with h0 | ⟨s', e, hs⟩
  · subst h0
    simp at hh
    exact absurd hh hc
  · rw [List.concat_eq_append] at hs
    subst hs
    have hpair : [e, c] <:+: s' ++ [e] ++ c :: x ++ t := ⟨s', x ++ t, by simp⟩
    rcases List.isChain_pair.1 (hL.infix hpair) with he | hc0
    · subst he
      exact ⟨s', t, by simp⟩
    · exact absurd hc0 hc

theorem ext_right {L : List ℕ} (hL : List.IsChain (fun c d => c = 0 ∨ d = 0) L)
    (hl : L.getLast? = some 0) {d : ℕ} (hd : d ≠ 0) {x : List ℕ}
    (hx : x ++ [d] <:+: L) : x ++ [d, 0] <:+: L := by
  obtain ⟨s, t, rfl⟩ := hx
  cases t with
  | nil =>
      simp at hl
      exact absurd hl hd
  | cons f t =>
      have hpair : [d, f] <:+: s ++ (x ++ [d]) ++ f :: t := ⟨s ++ x, t, by simp⟩
      rcases List.isChain_pair.1 (hL.infix hpair) with hd0 | hf
      · exact absurd hd0 hd
      · subst hf
        exact ⟨s, t, by simp⟩

theorem U_lt (hm : 1 ≤ m) : ∀ n, ∀ a ∈ U m n, a < m
  | 0 => by simp [U]
  | n + 1 => by
      intro a ha
      simp only [U, List.mem_append] at ha
      rcases ha with ha | ha
      · exact h_lt hm n a ha
      · exact U_lt hm n a ha

theorem no_double_h (hm : 2 ≤ m) (n : ℕ) : ¬ ([m - 1, m - 1] <:+: h m n) := by
  intro hx
  cases n with
  | zero =>
      have hmem : m - 1 ∈ h m 0 := hx.subset (by simp)
      simp [h] at hmem
      omega
  | succ n =>
      simp only [h] at hx
      have hc : List.IsChain (fun c d => c = 0 ∨ d = 0) (subst m (h m n)) :=
        (chain_subst0 m (h m n)).prefix (List.prefix_append _ _)
      rcases List.isChain_pair.1 (hc.infix hx) with e | e <;> omega

theorem mod_succ_cases (hm : 2 ≤ m) (j : ℕ) :
    (j % m + 1 < m ∧ (j + 1) % m = j % m + 1) ∨ (j % m + 1 = m ∧ (j + 1) % m = 0) := by
  have hadd : (j + 1) % m = (j % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hlt : j % m < m := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (j % m + 1) m with h1 | h1
  · exact Or.inl ⟨h1, by rw [hadd, Nat.mod_eq_of_lt h1]⟩
  · have he : j % m + 1 = m := by omega
    exact Or.inr ⟨he, by rw [hadd, he, Nat.mod_self]⟩

/-- Paper Lemma 3 (L*): `(k mod m) · h_{k-1}^-` is not a factor of `U m k = u_{k+1}`. -/
theorem Lstar (hm : 3 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ((k % m) :: (h m (k - 1)).dropLast <:+: U m k) := by
  induction k with
  | zero => exact absurd hk (by omega)
  | succ j ih =>
    intro hx
    by_cases hsmall : j + 1 < m
    · have hmem : (j + 1) % m ∈ U m (j + 1) := hx.subset (by simp)
      rw [Nat.mod_eq_of_lt hsmall] at hmem
      have := U_le_small (m := m) (n := j + 1) (by omega) _ hmem
      omega
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at hx ih'
      obtain ⟨r, hr⟩ : ∃ r, r = (n + 1) % m := ⟨_, rfl⟩
      rw [← hr] at ih'
      have hr_lt : r < m := by rw [hr]; exact Nat.mod_lt _ (by omega)
      rw [U_subst (by omega)] at hx
      have hLc := chain_subst0 m (U m (n + 1))
      have hLh := head_subst0 m (U m (n + 1))
      have hLl : (subst m (U m (n + 1)) ++ [0]).getLast? = some 0 := by simp
      -- step 1: phi r ++ (h m (n+1))^- occurs
      have h1 : phi m r ++ (h m (n + 1)).dropLast <:+: subst m (U m (n + 1)) ++ [0] := by
        rcases mod_succ_cases (m := m) (by omega) (n + 1) with ⟨hlt, hmod⟩ | ⟨heq, hmod⟩
        · rw [← hr] at hlt hmod
          rw [hmod] at hx
          have hext := ext_left hLc hLh (show r + 1 ≠ 0 by omega) hx
          have hphi : phi m r = [0, r + 1] := by simp [phi, hlt]
          rw [hphi]
          simpa using hext
        · rw [← hr] at heq
          rw [hmod] at hx
          have hphi : phi m r = [0] := by simp [phi, heq]
          rw [hphi]
          simpa using hx
      -- step 2: write h m n = a ++ [b]
      have hhn : h m n ≠ [] := by
        intro h0
        have := h_head m n
        rw [h0] at this
        simp at this
      obtain ⟨a, b, hab⟩ : ∃ a b, h m n = a ++ [b] := by
        rcases List.eq_nil_or_concat (h m n) with h0 | ⟨a, b, hab⟩
        · exact absurd h0 hhn
        · exact ⟨a, b, by simpa using hab⟩
      have hb_lt : b < m := h_lt (by omega) n b (by rw [hab]; simp)
      have hsucc : h m (n + 1) = subst m a ++ phi m b := by
        rw [show h m (n + 1) = subst m (h m n) from rfl, hab, subst_append, subst_cons,
          subst_nil, List.append_nil]
      have hdl : (h m n).dropLast = a := by rw [hab, List.dropLast_concat]
      rw [hdl] at ih'
      have hya : ∀ x ∈ r :: a, x < m := by
        intro x hxm
        rcases List.mem_cons.1 hxm with rfl | hxa
        · exact hr_lt
        · exact h_lt (by omega) n x (by rw [hab]; exact List.mem_append_left _ hxa)
      -- step 3: subst (r :: a) ++ [0] occurs
      have hkey : subst m (r :: a) ++ [0] <:+: subst m (U m (n + 1)) ++ [0] := by
        rw [subst_cons]
        by_cases hb : b + 1 < m
        · have hphib : phi m b = [0, b + 1] := by simp [phi, hb]
          rw [hsucc, hphib] at h1
          simpa [List.dropLast_append_cons] using h1
        · have hbm : b = m - 1 := by omega
          have hphib : phi m b = [0] := by simp [phi, hb]
          rw [hsucc, hphib, List.dropLast_concat] at h1
          have ha : a ≠ [] := by
            intro ha0
            have := h_head m n
            rw [hab, ha0] at this
            simp at this
            omega
          obtain ⟨a', c, hac⟩ : ∃ a' c, a = a' ++ [c] := by
            rcases List.eq_nil_or_concat a with h0 | ⟨a', c, hac⟩
            · exact absurd h0 ha
            · exact ⟨a', c, by simpa using hac⟩
          have hc_lt : c < m := h_lt (by omega) n c (by rw [hab, hac]; simp)
          have hc : c + 1 < m := by
            by_contra hcm
            apply no_double_h (m := m) (by omega) n
            rw [hab, hac]
            exact ⟨a', [], by rw [hbm, show c = m - 1 by omega]; simp⟩
          have hphic : phi m c = [0, c + 1] := by simp [phi, hc]
          rw [hac, subst_append, subst_cons, subst_nil, List.append_nil, hphic] at h1 ⊢
          have h1' : (phi m r ++ subst m a' ++ [0]) ++ [c + 1] <:+:
              subst m (U m (n + 1)) ++ [0] := by simpa using h1
          have := ext_right hLc hLl (show c + 1 ≠ 0 by omega) h1'
          simpa using this
      exact ih' (desubst_infix_core m (U m (n + 1)) (r :: a) (by omega) hya
        (U_lt (by omega) (n + 1)) hkey)

theorem Lstar_full (hm : 3 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ((k % m) :: h m (k - 1) <:+: U m k) := by
  intro hx
  exact Lstar hm hk
    (List.IsInfix.trans ((List.prefix_cons_inj _).2 (List.dropLast_prefix _)).isInfix hx)

/-- Corollary 4: the reversed form, via the palindromicity of `U m k`. -/
theorem Lstar_rev (hm : 3 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ((h m (k - 1)).reverse ++ [k % m] <:+: U m k) := by
  intro hx
  apply Lstar_full hm hk
  have hr := List.reverse_infix.2 hx
  rw [List.reverse_append, List.reverse_reverse, List.reverse_singleton, List.singleton_append,
    U_pal (m := m) (by omega) k] at hr
  exact hr

end MBonacciCC
