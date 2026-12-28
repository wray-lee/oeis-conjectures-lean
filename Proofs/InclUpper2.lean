import Proofs.InclUtil
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Factorial.Basic

open Incl InclUpperAux

namespace InclUpper

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Pigeonhole: among `P * T <= N` indices into a `P`-element type, some fiber has `T` elements. -/
theorem exists_equal_sublist {F : Type*} [DecidableEq F] [Fintype F] [Nonempty F] {P N T : Nat}
    (hcard : Fintype.card F = P) (hT : 0 < T) {f : Fin N → F}
    (hN : P * T <= N) : ∃ c : F, ∃ sub : Finset (Fin N), sub.card = T ∧
      ∀ x ∈ sub, f x = c := by
  classical
  by_contra hcon
  push Not at hcon
  have hlt : ∀ c : F, (Finset.univ.filter (fun x : Fin N => f x = c)).card < T := by
    intro c
    by_contra hge
    push Not at hge
    obtain ⟨sub, hsub, hcard_eq⟩ := Finset.exists_subset_card_eq hge
    obtain ⟨x, hxsub, hxne⟩ := hcon c sub hcard_eq
    have h1 : x ∈ Finset.univ.filter (fun x : Fin N => f x = c) := hsub hxsub
    exact hxne (Finset.mem_filter.mp h1).2
  have hfib : ∑ c : F, (Finset.univ.filter (fun x : Fin N => f x = c)).card = N := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset F)) (f := f)
      (fun x _ => Finset.mem_univ (f x))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hsum : ∑ c : F, (Finset.univ.filter (fun x : Fin N => f x = c)).card < P * T := by
    calc ∑ c : F, (Finset.univ.filter (fun x : Fin N => f x = c)).card <
          ∑ _c : F, T := Finset.sum_lt_sum (fun c _ => le_of_lt (hlt c)) (by
          exact ⟨Classical.arbitrary F, Finset.mem_univ _, hlt (Classical.arbitrary F)⟩)
      _ = P * T := by
          rw [Finset.sum_const, Finset.card_univ, hcard]
          simp [smul_eq_mul]
  omega

theorem midList_cons {X G : List V} {Gs : List (List V)} :
    (((G :: Gs).map (fun G => X ++ G)) ++ [X]).flatten =
    (X ++ G) ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) := by
  simp [List.flatten_append, List.flatten_cons, List.append_assoc]

theorem wend_middle {v : V} {X : List V} (hX : wend v X = v) :
    ∀ (Gs : List (List V)), (∀ G ∈ Gs, wend v G = v) →
    wend v (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) = v := by
  intro Gs
  induction Gs with
  | nil =>
    intro _
    simp only [List.map_nil, List.nil_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    exact hX
  | cons G Gs ih =>
    intro hG
    rw [midList_cons, wend_append]
    have h1 : wend v (X ++ G) = v := by
      rw [wend_append, hX]
      exact hG G List.mem_cons_self
    rw [h1]
    exact ih (fun G' hG' => hG G' (List.mem_cons_of_mem G hG'))

theorem kept_middle_aux {v : V} {X : List V} (hX : wend v X = v) :
    ∀ (Gs : List (List V)), (∀ G ∈ Gs, wend v G = v) →
    ∀ (s : V) (A B : List V), wend s A = v →
    ∀ t : Nat, t <= Gs.length + 1 →
    Kept s (A ++ repList X t ++ B)
      (A ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) ++ B) := by
  intro Gs
  induction Gs with
  | nil =>
    intro _ s A B hAend t ht
    have hmidnil : ((([] : List (List V)).map (fun G => X ++ G)) ++ [X]).flatten = X := by
      simp
    rw [hmidnil]
    cases t with
    | zero =>
      have hr0 : repList X 0 = [] := rfl
      rw [hr0]
      simp only [List.append_nil]
      have h2 : Kept (wend s A) B (X ++ B) := by
        rw [hAend]
        exact kept_append_closed_left hX
      have h3 := Kept.append (Kept.refl s A) h2
      simpa only [List.append_assoc] using h3
    | succ t' =>
      have ht' : t' = 0 := by
        simp only [List.length_nil] at ht
        omega
      subst ht'
      have hr0 : repList X 0 = [] := rfl
      rw [repList_succ, hr0, List.append_nil]
      exact Kept.refl s ((A ++ X) ++ B)
  | cons G Gs ih =>
    intro hG s A B hAend t ht
    have hG' : ∀ G' ∈ Gs, wend v G' = v :=
      fun G' hG' => hG G' (List.mem_cons_of_mem G hG')
    have hGv : wend v G = v := hG G List.mem_cons_self
    rw [midList_cons]
    cases t with
    | zero =>
      have hr0 : repList X 0 = [] := rfl
      rw [hr0]
      simp only [List.append_nil]
      have hM : wend v ((X ++ G) ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten)) = v := by
        rw [wend_append, wend_append, hX, hGv]
        exact wend_middle hX Gs hG'
      have h2 : Kept (wend s A) B (((X ++ G) ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten)) ++ B) := by
        rw [hAend]
        exact kept_append_closed_left hM
      have h3 := Kept.append (Kept.refl s A) h2
      simpa only [List.append_assoc] using h3
    | succ t' =>
      have ht' : t' <= Gs.length + 1 := by
        simp only [List.length_cons] at ht
        omega
      rw [repList_succ]
      have hXG : Kept v X (X ++ G) := by
        refine ⟨by rw [wend_append, hX]; exact hGv.symm, ?_⟩
        rw [edges_append]
        exact List.sublist_append_left _ _
      have hIH : Kept v (repList X t')
          (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) := by
        have h := ih hG' v [] [] (by simp) t' ht'
        simpa only [List.nil_append, List.append_nil] using h
      have hmid : Kept v (X ++ repList X t')
          ((X ++ G) ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten)) := by
        apply Kept.append hXG
        rwa [wend_append, hX, hGv]
      have hA2 : Kept (wend s A) (X ++ repList X t')
          ((X ++ G) ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten)) := by
        rw [hAend]
        exact hmid
      have hAX := Kept.append (Kept.refl s A) hA2
      have hfin := Kept.append hAX (Kept.refl _ B)
      simpa only [List.append_assoc] using hfin

theorem length_middle_modEq {X : List V} {d : Nat} (hX : X.length = d) :
    ∀ (Gs : List (List V)), (∀ G ∈ Gs, d ∣ G.length) →
    (((Gs.map (fun G => X ++ G)) ++ [X]).flatten).length ≡ 0 [MOD d] := by
  intro Gs
  induction Gs with
  | nil =>
    intro _
    simp only [List.map_nil, List.nil_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [hX]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl d)
  | cons G Gs ih =>
    intro hG
    rw [midList_cons, List.length_append]
    have h1 : (X ++ G).length ≡ 0 [MOD d] := by
      rw [List.length_append, hX]
      exact Nat.modEq_zero_iff_dvd.mpr
        (Nat.dvd_add (dvd_refl d) (hG G List.mem_cons_self))
    have h2 := ih (fun G' hG' => hG G' (List.mem_cons_of_mem G hG'))
    have h3 := h1.add h2
    simpa using h3


/-- Step 1: decomposition of a long walk around `q` equal windows; feeds `exists_step2_aux`. -/
theorem step1_decomp {n q : Nat} (hn : 2 <= n) (hq : n * (n - 1) + 2 <= q)
    (hcard : Fintype.card V = n)
    {s : V} {W : List V}
    (hW0 : W.length = n * n.factorial * (q * n ^ (n + 1)) + n * (n - 1)) :
    ∃ (v : V) (X A B : List V) (d : Nat) (Gs : List (List V)),
      1 <= d ∧ d <= n ∧ wend v X = v ∧ X.length = d ∧
      (∀ x y : Nat, x < y → y < X.length → pos v X x ≠ pos v X y) ∧
      wend s A = v ∧ wend v B = wend s W ∧
      Gs.length + 1 = q ∧
      (∀ G ∈ Gs, wend v G = v ∧ d ∣ G.length) ∧
      W = A ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) ++ B := by
  classical
  obtain ⟨SA, SB, hseg⟩ := exists_seg_choice n hcard
  set L := n.factorial with hLdef
  set N := q * n ^ (n + 1) with hNdef
  have hW : W.length = n * L * (q * n ^ (n + 1)) + n * (n - 1) := by
    rw [hW0]
  have hLpos : 0 < L := Nat.factorial_pos n
  have hn2 : 2 <= n := hn
  have hn0 : 0 < n := by omega
  have hnpos : 0 < n := hn0
  have hq0 : 0 < q := by
    have h1 : 0 < n * (n - 1) := by
      apply Nat.mul_pos hn0
      omega
    omega
  have hPow : 0 < n ^ (n + 1) := Nat.pow_pos hn0
  have hNpos : 0 < N := Nat.mul_pos hq0 hPow
  haveI : Nonempty V := ⟨s⟩
  set word : Fin N → (Fin (n + 1) → V) := fun k j => pos s W (k.val * (n * L) + j.val) with hworddef
  have hcardFun : Fintype.card (Fin (n + 1) → V) = n ^ (n + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard]
  have hleN : n ^ (n + 1) * q <= N := by
    rw [hNdef, Nat.mul_comm]
  obtain ⟨c0, sub, hsubcard, hsubeq⟩ :=
    exists_equal_sublist hcardFun hq0 hleN (f := word)
  have hsubne : sub.Nonempty := Finset.card_pos.mp (by omega : 0 < sub.card)
  obtain ⟨k0, hk0memFin⟩ := hsubne
  set k0v := k0.val with hk0vdef
  have hwordapply : ∀ (k : Fin N) (j : Fin (n + 1)), word k j = pos s W (k.val * (n * L) + j.val) :=
    fun k j => rfl
  set v0 := pos s W (k0v * (n * L)) with hv0def
  set win0 : List V := (W.drop (k0v * (n * L))).take n with hwin0def
  have hwin0len : win0.length = n := by
    have h1 : k0v * (n * L) + n <= W.length := by
      have hk0lt : k0v < N := k0.isLt
      have h2 : (k0v + 1) * (n * L) <= N * (n * L) := by
        apply Nat.mul_le_mul_right
        exact Nat.succ_le_of_lt hk0lt
      have h3 : N * (n * L) = n * L * (q * n ^ (n + 1)) := by
        rw [hNdef]
        ring
      have h4 : k0v * (n * L) + n <= k0v * (n * L) + n * L := by
        have h5 : n <= n * L := by
          calc n = n * 1 := (Nat.mul_one n).symm
            _ <= n * L := Nat.mul_le_mul_left n hLpos
        omega
      have h6 : k0v * (n * L) + n <= N * (n * L) := le_trans h4 (by
        have h7 : (k0v + 1) * (n * L) = k0v * (n * L) + n * L := by ring
        omega)
      rw [h3] at h6
      rw [hW]
      omega
    rw [hwin0def, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega : n <= W.length - k0v * (n * L))]
  obtain ⟨hSA_lt, hSB_le, hSAeq, hSAsimple⟩ := hseg v0 win0 hwin0len
  set a0 := SA v0 win0 with ha0def
  set b0 := SB v0 win0 with hb0def
  set X : List V := (win0.drop a0).take (b0 - a0) with hXdef
  set d := b0 - a0 with hddef
  set v := pos v0 win0 a0 with hvdef
  have hapos : a0 + (b0 - a0) = b0 := by omega
  have hXlen : X.length = d := by
    rw [hXdef, List.length_take, List.length_drop, hwin0len, hddef]
    rw [Nat.min_eq_left (by omega : b0 - a0 <= n - a0)]
  have hdpos : d = b0 - a0 := rfl
  have hd1 : 1 <= d := by omega
  have hdn : d <= n := by omega
  have hXclosed : wend v X = v := by
    have h2 := pos_gap v0 win0 (a := a0) (m := b0 - a0) (by omega)
    rw [hapos, ← hSAeq] at h2
    show wend (pos v0 win0 a0) ((win0.drop a0).take (b0 - a0)) = pos v0 win0 a0
    exact h2.symm
  have hXsimple : ∀ x y : Nat, x < y → y < X.length → pos v X x ≠ pos v X y := by
    intro x y hxy hy hcontra
    have hpx : pos v X x = pos v0 win0 (a0 + x) := by
      have h1 := pos_gap v0 win0 (a := a0) (m := x) (by rw [hXlen] at hy; omega)
      rw [← hvdef] at h1
      have h2 : pos v X x = wend v ((win0.drop a0).take x) := by
        have h3 : min x (b0 - a0) = x := Nat.min_eq_left (by omega)
        show wend v (X.take x) = wend v ((win0.drop a0).take x)
        rw [hXdef, hddef, List.take_take, h3]
      rw [h2, ← h1]
    have hpy : pos v X y = pos v0 win0 (a0 + y) := by
      have h1 := pos_gap v0 win0 (a := a0) (m := y) (by rw [hXlen] at hy; omega)
      rw [← hvdef] at h1
      have h2 : pos v X y = wend v ((win0.drop a0).take y) := by
        have h3 : min y (b0 - a0) = y := Nat.min_eq_left (by omega)
        show wend v (X.take y) = wend v ((win0.drop a0).take y)
        rw [hXdef, hddef, List.take_take, h3]
      rw [h2, ← h1]
    rw [hpx, hpy] at hcontra
    exact (hSAsimple (a0 + x) (a0 + y) (by omega) (by omega) (by omega)) hcontra
  have hpos_bridge : ∀ (j : Nat) (hj : j <= n),
      pos v0 ((W.drop (k0v * (n * L))).take n) j = pos s W (k0v * (n * L) + j) := by
    intro j hj
    have h1 : ((W.drop (k0v * (n * L))).take n).take j =
        (W.drop (k0v * (n * L))).take j := by
      rw [List.take_take, Nat.min_eq_left hj]
    have h2 : (W.take ((k0v * (n * L)) + j)) = (W.take (k0v * (n * L))) ++ ((W.drop (k0v * (n * L))).take j) := take_add_eq _ _ _
    calc pos v0 ((W.drop (k0v * (n * L))).take n) j
        = wend v0 (((W.drop (k0v * (n * L))).take n).take j) := rfl
      _ = wend v0 ((W.drop (k0v * (n * L))).take j) := by rw [h1]
      _ = wend (wend s (W.take (k0v * (n * L)))) ((W.drop (k0v * (n * L))).take j) := rfl
      _ = wend s ((W.take (k0v * (n * L))) ++ ((W.drop (k0v * (n * L))).take j)) := (wend_append _ _ _).symm
      _ = wend s (W.take ((k0v * (n * L)) + j)) := by rw [← h2]
      _ = pos s W ((k0v * (n * L)) + j) := rfl
  set idxs : List (Fin N) := sub.sort (· ≤ ·) with hidxsdef
  have hidxlen : idxs.length = q := by
    rw [hidxsdef, Finset.length_sort, hsubcard]
  set ks : List Nat := idxs.map Fin.val with hksdef
  have hklen : ks.length = q := by rw [hksdef, List.length_map, hidxlen]
  have hkne : ks ≠ [] := by
    intro hcontra
    rw [hksdef, List.map_eq_nil_iff] at hcontra
    rw [hcontra] at hidxlen
    simp at hidxlen
    omega
  have hk0inks : k0.val ∈ ks := by
    rw [hksdef, List.mem_map]
    exact ⟨k0, by rw [hidxsdef, Finset.mem_sort]; exact hk0memFin, rfl⟩
  set p : Nat → Nat := fun k => k * (n * L) with hpdef
  have hwordpos : ∀ (k : Fin N) (hk : k ∈ sub) (j : Nat) (hj : j <= n),
      pos s W (p k.val + j) = c0 ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro k hk j hj
    have h1 : word k ⟨j, Nat.lt_succ_of_le hj⟩ = c0 ⟨j, Nat.lt_succ_of_le hj⟩ := congrFun (hsubeq k hk) ⟨j, Nat.lt_succ_of_le hj⟩
    have h2 : word k ⟨j, Nat.lt_succ_of_le hj⟩ = pos s W (p k.val + j) := rfl
    rw [h2] at h1
    exact h1
  have hposA : ∀ (k : Fin N) (hk : k ∈ sub), pos s W (p k.val + a0) = v := by
    intro k hk
    have h1 := hwordpos k hk a0 (by omega)
    have h2 := hwordpos k0 hk0memFin a0 (by omega)
    have h3 : c0 ⟨a0, Nat.lt_succ_of_le (by omega : a0 <= n)⟩ = v := by
      have h4 : pos s W (p k0.val + a0) = v := by
        have h5 : pos s W (p k0.val + a0) = pos v0 win0 a0 := by
          rw [← hpos_bridge a0 (by omega)]
        rw [h5]
      rw [← h4, h2]
    rw [h1, h3]
  have hposB : ∀ (k : Fin N) (hk : k ∈ sub), pos s W (p k.val + b0) = v := by
    intro k hk
    have h1 := hwordpos k hk b0 (by omega)
    have h2 := hwordpos k0 hk0memFin b0 (by omega)
    have h3 : c0 ⟨b0, Nat.lt_succ_of_le (by omega : b0 <= n)⟩ = v := by
      have h4 : pos s W (p k0.val + b0) = v := by
        have h5 : pos s W (p k0.val + b0) = pos v0 win0 b0 := by
          rw [← hpos_bridge b0 (by omega)]
        rw [h5, ← hSAeq]
      rw [← h4, h2]
    rw [h1, h3]
  -- sortedness and index facts
  have hsorted_sub : (sub.sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort sub
  have hsorted : idxs.SortedLT := hsorted_sub

  have hgetI : ∀ (i : Nat) (hi : i < idxs.length), (idxs[i]'hi).val = ks[i]'(by omega) := by
    intro i hi
    have h1 : ks[i]'(by omega) = Fin.val (idxs[i]'hi) := by
      simp only [hksdef, List.getElem_map]
    exact h1.symm

  have hmem_of_lt : ∀ (k : Fin N), k.val ∈ ks → k ∈ sub := by
    intro k hk
    rw [hksdef, List.mem_map] at hk
    obtain ⟨x, hxmem, hxval⟩ := hk
    have h2 : x = k := Fin.ext hxval
    rw [← h2]
    rw [hidxsdef, Finset.mem_sort] at hxmem
    exact hxmem

  have hk_lt : ∀ (k : Fin N), k.val < N := fun k => k.isLt
  have hkpair : ∀ (i : Nat) (hi : i + 1 < ks.length), ks[i]'(by omega) < ks[i + 1]'(by omega) := by
    intro i hi
    have hlen : ks.length = idxs.length := by rw [hksdef, List.length_map]
    have h1 : idxs[i]'(by omega) < idxs[i + 1]'(by omega) :=
      (List.SortedLT.getElem_lt_getElem_iff hsorted).mpr (Nat.lt_succ_self i)
    have h2 := hgetI i (by omega)
    have h3 := hgetI (i + 1) (by omega)
    omega

  -- gaps
  obtain ⟨khead, ktail, hks_eq⟩ : ∃ a l, ks = a :: l := by
    cases hkeq : ks with
    | nil => rw [hkeq] at hkne; exact absurd rfl hkne
    | cons a l => exact ⟨a, l, rfl⟩

  set Gs : List (List V) := (List.range (ks.length - 1)).map (fun i =>
    (W.drop (p (ks.getD i 0) + b0)).take (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0))) with hGsdef
  have hGslen : Gs.length = ks.length - 1 := by
    rw [hGsdef, List.length_map, List.length_range]
  have hgetD : ∀ (i : Nat) (hi : i < ks.length), ks.getD i 0 = ks[i]'hi := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

  have hnL : n ≤ n * L := by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * L := Nat.mul_le_mul_left n hLpos
  have hwinbound : ∀ (k : Fin N), p k.val + n ≤ W.length := by
    intro k
    have hklt : k.val < N := k.isLt
    have h1 : (k.val + 1) * (n * L) ≤ N * (n * L) :=
      Nat.mul_le_mul_right (n * L) (Nat.succ_le_of_lt hklt)
    have h2 : N * (n * L) = n * L * (q * n ^ (n + 1)) := by rw [hNdef]; ring
    have h3 : p k.val + n ≤ (k.val + 1) * (n * L) := by
      have hring : (k.val + 1) * (n * L) = p k.val + n * L := by simp only [hpdef]; ring
      omega
    rw [hW]
    omega
  have hdL : d ∣ L := Nat.dvd_factorial (by omega) hdn
  have hdNL : d ∣ n * L := by
    obtain ⟨t, ht⟩ := hdL
    exact ⟨n * t, by rw [ht]; ring⟩
  have hdvd_p : ∀ k : Nat, d ∣ p k := by
    intro k
    obtain ⟨t, ht⟩ := hdNL
    refine ⟨k * t, ?_⟩
    simp only [hpdef]
    rw [ht]; ring
  have hmemFin : ∀ x : Nat, x ∈ ks → ∃ k : Fin N, k.val = x ∧ k ∈ sub := by
    intro x hx
    have hx2 := hx
    have hlt : x < N := by
      rw [hksdef, List.mem_map] at hx2
      obtain ⟨y, _, hyval⟩ := hx2
      rw [← hyval]
      exact y.isLt
    exact ⟨⟨x, hlt⟩, rfl, hmem_of_lt ⟨x, hlt⟩ hx⟩

  have hgap_closed : ∀ G ∈ Gs, wend v G = v := by
    intro G hG
    rw [hGsdef, List.mem_map] at hG
    obtain ⟨i, hi_mem, rfl⟩ := hG
    have hi_range : i < ks.length - 1 := List.mem_range.mp hi_mem
    have hi1 : i + 1 < ks.length := by omega
    have hki : ks.getD i 0 ∈ ks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ks.length)]
      simp only [Option.getD_some]
      exact List.getElem_mem _
    have hki1 : ks.getD (i + 1) 0 ∈ ks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      simp only [Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨kiFin, hkiFin⟩ := hmemFin (ks.getD i 0) hki
    obtain ⟨ki1Fin, hki1Fin⟩ := hmemFin (ks.getD (i + 1) 0) hki1
    have hpos_i : pos s W (p (ks.getD i 0) + b0) = v := by
      rw [← hkiFin.1]
      exact hposB kiFin hkiFin.2
    have hpos_i1 : pos s W (p (ks.getD (i + 1) 0) + a0) = v := by
      rw [← hki1Fin.1]
      exact hposA ki1Fin hki1Fin.2
    have hlt : ks.getD i 0 < ks.getD (i + 1) 0 := by
      rw [hgetD i (by omega), hgetD (i + 1) hi1]
      exact hkpair i hi1
    have hstep : p (ks.getD i 0) + n * L ≤ p (ks.getD (i + 1) 0) := by
      have h1 : (ks.getD i 0 + 1) * (n * L) ≤ ks.getD (i + 1) 0 * (n * L) :=
        Nat.mul_le_mul_right (n * L) hlt
      have h2 : (ks.getD i 0 + 1) * (n * L) = p (ks.getD i 0) + n * L := by
        simp only [hpdef]; ring
      have h3 : p (ks.getD (i + 1) 0) = ks.getD (i + 1) 0 * (n * L) := by simp only [hpdef]
      omega
    have hle : p (ks.getD i 0) + b0 + (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)) = p (ks.getD (i + 1) 0) + a0 := by
      omega
    have hbound : p (ks.getD (i + 1) 0) + a0 ≤ W.length := by
      have hw := hwinbound ki1Fin
      rw [hki1Fin.1] at hw
      omega
    have hgap_end : wend v ((W.drop (p (ks.getD i 0) + b0)).take (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0))) = v := by
      have h1 := pos_gap s W (a := p (ks.getD i 0) + b0) (m := p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)) (by omega)
      rw [hle, hpos_i1] at h1
      rw [hpos_i] at h1
      exact h1.symm
    exact hgap_end
  have hgap_dvd : ∀ G ∈ Gs, d ∣ G.length := by
    intro G hG
    rw [hGsdef, List.mem_map] at hG
    obtain ⟨i, hi_mem, rfl⟩ := hG
    have hi_range : i < ks.length - 1 := List.mem_range.mp hi_mem
    have hi1 : i + 1 < ks.length := by omega
    obtain ⟨kiFin, hkiFin⟩ := hmemFin (ks.getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ks.length)]
      simp only [Option.getD_some]
      exact List.getElem_mem _)
    obtain ⟨ki1Fin, hki1Fin⟩ := hmemFin (ks.getD (i + 1) 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      simp only [Option.getD_some]
      exact List.getElem_mem _)
    have hlt : ks.getD i 0 < ks.getD (i + 1) 0 := by
      rw [hgetD i (by omega), hgetD (i + 1) hi1]
      exact hkpair i hi1
    have hstep : p (ks.getD i 0) + n * L ≤ p (ks.getD (i + 1) 0) := by
      have h1 : (ks.getD i 0 + 1) * (n * L) ≤ ks.getD (i + 1) 0 * (n * L) :=
        Nat.mul_le_mul_right (n * L) hlt
      have h2 : (ks.getD i 0 + 1) * (n * L) = p (ks.getD i 0) + n * L := by
        simp only [hpdef]; ring
      have h3 : p (ks.getD (i + 1) 0) = ks.getD (i + 1) 0 * (n * L) := by simp only [hpdef]
      omega
    have hlenG : ((W.drop (p (ks.getD i 0) + b0)).take (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0))).length
        = p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0) := by
      rw [List.length_take, List.length_drop]
      apply Nat.min_eq_left
      have hw := hwinbound ki1Fin
      rw [hki1Fin.1] at hw
      omega
    have hexpr : p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)
        = (p (ks.getD (i + 1) 0) - p (ks.getD i 0)) - d := by omega
    rw [hlenG, hexpr]
    obtain ⟨c2, hc2⟩ := hdvd_p (ks.getD (i + 1) 0)
    obtain ⟨c1, hc1⟩ := hdvd_p (ks.getD i 0)
    have hple : p (ks.getD i 0) + d ≤ p (ks.getD (i + 1) 0) := by
      have hdle : d ≤ n * L := le_trans hdn hnL
      omega
    have h1 : d * c1 + d ≤ d * c2 := by rw [← hc1, ← hc2]; omega
    have hcge : c1 + 1 ≤ c2 := by
      by_contra hcon
      push_neg at hcon
      have hle2 : d * (c2 + 1) ≤ d * (c1 + 1) := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_succ, Nat.mul_succ] at hle2
      omega
    refine ⟨c2 - c1 - 1, ?_⟩
    rw [hc2, hc1, Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
  have hsegX : ∀ k : Fin N, k ∈ sub → (W.drop (p k.val + a0)).take d = X := by
    intro k hk
    have hwk := hwinbound k
    have hw0 := hwinbound k0
    have hposWin : ∀ j : Nat, j ≤ n → pos s W (p k.val + j) = pos s W (p k0.val + j) := by
      intro j hj
      rw [hwordpos k hk j hj, hwordpos k0 hk0memFin j hj]
    have hunfold : (W.drop (p k.val + a0)).take (b0 - a0) = (win0.drop a0).take (b0 - a0) := by
      apply List.ext_getElem
      · rw [List.length_take, List.length_take, List.length_drop, List.length_drop, hwin0len]
        rw [Nat.min_eq_left (by omega : b0 - a0 ≤ W.length - (p k.val + a0)),
          Nat.min_eq_left (by omega : b0 - a0 ≤ n - a0)]
      · intro i hi1 hi2
        have hi3 : i < b0 - a0 := by
          rw [List.length_take, List.length_drop, hwin0len,
            Nat.min_eq_left (by omega : b0 - a0 ≤ n - a0)] at hi2
          exact hi2
        have hi4 : a0 + i < n := by omega
        have hs1 : pos s W (p k.val + (a0 + i + 1)) = W[p k.val + (a0 + i)]'(by omega) := by
          have h := pos_succ s W (p k.val + (a0 + i)) (by omega)
          rwa [show p k.val + (a0 + i) + 1 = p k.val + (a0 + i + 1) by omega] at h
        have hs2 : pos s W (p k0.val + (a0 + i + 1)) = W[p k0.val + (a0 + i)]'(by omega) := by
          have h := pos_succ s W (p k0.val + (a0 + i)) (by omega)
          rwa [show p k0.val + (a0 + i) + 1 = p k0.val + (a0 + i + 1) by omega] at h
        have hWij : W[p k.val + (a0 + i)]'(by omega) = W[p k0.val + (a0 + i)]'(by omega) :=
          hs1.symm.trans ((hposWin (a0 + i + 1) (by omega)).trans hs2)
        have htake : win0[a0 + i]'(by omega) = W[p k0.val + (a0 + i)]'(by omega) := by
          show ((W.drop (p k0.val)).take n)[a0 + i]'(by
            rw [List.length_take, List.length_drop]; omega) = W[p k0.val + (a0 + i)]'(by omega)
          rw [List.getElem_take, List.getElem_drop]
        calc ((W.drop (p k.val + a0)).take (b0 - a0))[i]'hi1
            = W[p k.val + (a0 + i)]'(by omega) := by
              have hs : W[p k.val + (a0 + i)]'(by omega) = W[p k.val + a0 + i]'(by omega) := by
                congr 1
                omega
              have hte : ((W.drop (p k.val + a0)).take (b0 - a0))[i]'hi1 = W[p k.val + a0 + i]'(by omega) := by
                rw [List.getElem_take, List.getElem_drop]
              rw [hte, hs]
          _ = W[p k0.val + (a0 + i)]'(by omega) := hWij
          _ = win0[a0 + i]'(by omega) := htake.symm
          _ = ((win0.drop a0).take (b0 - a0))[i]'hi2 := by
              have hgt : ((win0.drop a0).take (b0 - a0))[i]'hi2 = win0[a0 + i]'(by omega) := by
                rw [List.getElem_take, List.getElem_drop]
              exact hgt.symm
    exact hunfold
  -- decomposition by induction on j
  have hdecomp : ∀ j : Nat, j ≤ ks.length - 1 →
      W.drop (p (ks.getD 0 0) + a0) =
        (((List.range j).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
          ((W.drop (p (ks.getD i 0) + b0)).take
            (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++
          [((W.drop (p (ks.getD j 0) + a0)).take d)]).flatten ++
        W.drop (p (ks.getD j 0) + b0) := by
    intro j
    induction j with
    | zero =>
      intros _
      calc W.drop (p (ks.getD 0 0) + a0)
          = ((W.drop (p (ks.getD 0 0) + a0)).take d) ++ W.drop (p (ks.getD 0 0) + b0) := by
            have h1 : (W.drop (p (ks.getD 0 0) + a0)).take d ++ (W.drop (p (ks.getD 0 0) + a0)).drop d = W.drop (p (ks.getD 0 0) + a0) := List.take_append_drop d _
            have h2 : (W.drop (p (ks.getD 0 0) + a0)).drop d = W.drop (p (ks.getD 0 0) + b0) := by
              rw [List.drop_drop]
              congr 1
              simp only [hddef]
              omega
            rw [h2] at h1
            exact h1.symm
        _ = (((List.range 0).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
              ((W.drop (p (ks.getD i 0) + b0)).take
                (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++
              [((W.drop (p (ks.getD 0 0) + a0)).take d)]).flatten ++
            W.drop (p (ks.getD 0 0) + b0) := by
            simp only [List.range_zero, List.map_nil, List.nil_append, List.flatten_singleton, List.nil_append]
    | succ j ih =>
      intro hj
      have hjle : j ≤ ks.length - 1 := by omega
      have hij : j + 1 ≤ ks.length - 1 := hj
      have hih := ih hjle
      obtain ⟨kjFin, hkjFin⟩ := hmemFin (ks.getD j 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        exact List.getElem_mem _)
      obtain ⟨kj1Fin, hkj1Fin⟩ := hmemFin (ks.getD (j + 1) 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        exact List.getElem_mem _)
      have hXj : (W.drop (p (ks.getD j 0) + a0)).take d = X := by
        rw [← hkjFin.1]
        exact hsegX kjFin hkjFin.2
      have hXj1 : (W.drop (p (ks.getD (j + 1) 0) + a0)).take d = X := by
        rw [← hkj1Fin.1]
        exact hsegX kj1Fin hkj1Fin.2
      have hsplit : W.drop (p (ks.getD j 0) + b0) =
          ((W.drop (p (ks.getD j 0) + b0)).take
            (p (ks.getD (j + 1) 0) + a0 - (p (ks.getD j 0) + b0))) ++
          ((W.drop (p (ks.getD j 0) + b0)).drop
            (p (ks.getD (j + 1) 0) + a0 - (p (ks.getD j 0) + b0))) := by
        rw [List.take_append_drop]
      have hdrop2 : (W.drop (p (ks.getD j 0) + b0)).drop
            (p (ks.getD (j + 1) 0) + a0 - (p (ks.getD j 0) + b0)) =
          W.drop (p (ks.getD (j + 1) 0) + a0) := by
        rw [List.drop_drop]
        congr 1
        have hlt : ks.getD j 0 < ks.getD (j + 1) 0 := by
          rw [hgetD j (by omega), hgetD (j + 1) (by omega)]
          exact hkpair j (by omega)
        have hstep : p (ks.getD j 0) + n * L ≤ p (ks.getD (j + 1) 0) := by
          have h1 : (ks.getD j 0 + 1) * (n * L) ≤ ks.getD (j + 1) 0 * (n * L) :=
            Nat.mul_le_mul_right (n * L) hlt
          have h2 : (ks.getD j 0 + 1) * (n * L) = p (ks.getD j 0) + n * L := by
            simp only [hpdef]; ring
          have h3 : p (ks.getD (j + 1) 0) = ks.getD (j + 1) 0 * (n * L) := by simp only [hpdef]
          omega
        omega
      have hstep1 : (((List.range (j + 1)).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
            ((W.drop (p (ks.getD i 0) + b0)).take
              (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++
            [((W.drop (p (ks.getD (j + 1) 0) + a0)).take d)]).flatten =
          (((List.range j).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
            ((W.drop (p (ks.getD i 0) + b0)).take
              (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++
            [(((W.drop (p (ks.getD j 0) + a0)).take d) ++
              ((W.drop (p (ks.getD j 0) + b0)).take
                (p (ks.getD (j + 1) 0) + a0 - (p (ks.getD j 0) + b0))))
             ++ ((W.drop (p (ks.getD (j + 1) 0) + a0)).take d)]).flatten := by
        rw [List.range_succ, List.map_append, List.append_assoc, List.flatten_append]
        simp [List.append_assoc]
      calc W.drop (p (ks.getD 0 0) + a0)
          = (((List.range j).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
                ((W.drop (p (ks.getD i 0) + b0)).take
                  (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++
                [((W.drop (p (ks.getD j 0) + a0)).take d)]).flatten ++
              W.drop (p (ks.getD j 0) + b0) := hih
        _ = ((((List.range j).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
                ((W.drop (p (ks.getD i 0) + b0)).take
                  (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++
                [(((W.drop (p (ks.getD j 0) + a0)).take d) ++
                  ((W.drop (p (ks.getD j 0) + b0)).take
                    (p (ks.getD (j + 1) 0) + a0 - (p (ks.getD j 0) + b0))))]).flatten ++
              (W.drop (p (ks.getD (j + 1) 0) + a0))) := by
            conv_lhs => rw [hsplit]
            rw [hdrop2]
            simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]
        _ = (((List.range (j + 1)).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
                ((W.drop (p (ks.getD i 0) + b0)).take
                  (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++
              [((W.drop (p (ks.getD (j + 1) 0) + a0)).take d)]).flatten ++
            W.drop (p (ks.getD (j + 1) 0) + b0) := by
            have hsplit1 : W.drop (p (ks.getD (j + 1) 0) + a0) =
                ((W.drop (p (ks.getD (j + 1) 0) + a0)).take d) ++
                W.drop (p (ks.getD (j + 1) 0) + b0) := by
              have h1 := (List.take_append_drop d (W.drop (p (ks.getD (j + 1) 0) + a0))).symm
              rw [List.drop_drop] at h1
              have h2 : p (ks.getD (j + 1) 0) + a0 + d = p (ks.getD (j + 1) 0) + b0 := by
                simp only [hddef]; omega
              rw [h2] at h1
              exact h1
            rw [List.range_succ, List.map_append]
            simp only [List.map_singleton, List.flatten_append, List.flatten_singleton, List.append_assoc, ← hsplit1]
  -- final decomposition W = A ++ middle ++ B
  obtain ⟨kheadFin, hkheadFin⟩ := hmemFin (ks.getD 0 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    exact List.getElem_mem _)
  obtain ⟨kF, hkFval, hkFsub⟩ := hmemFin (ks.getD (ks.length - 1) 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    exact List.getElem_mem _)
  have hmid_eq : (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) =
      (((List.range (ks.length - 1)).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
        ((W.drop (p (ks.getD i 0) + b0)).take
          (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++
        [((W.drop (p (ks.getD (ks.length - 1) 0) + a0)).take d)]).flatten := by
    have e1 : (Gs.map (fun G => X ++ G)) =
        (List.range (ks.length - 1)).map (fun i => X ++ ((W.drop (p (ks.getD i 0) + b0)).take
          (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))) := by
      rw [hGsdef, List.map_map]
      rfl
    have hXlast : (W.drop (p (ks.getD (ks.length - 1) 0) + a0)).take d = X := by
      rw [← hkFval]
      exact hsegX kF hkFsub
    have hmapeq : (List.range (ks.length - 1)).map (fun i => X ++ ((W.drop (p (ks.getD i 0) + b0)).take
          (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))) =
        (List.range (ks.length - 1)).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++
          ((W.drop (p (ks.getD i 0) + b0)).take
            (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))) ) := by
      apply List.map_congr_left
      intro i hi_mem
      have hi_range : i < ks.length - 1 := List.mem_range.mp hi_mem
      obtain ⟨kiFin, hkiFin⟩ := hmemFin (ks.getD i 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        exact List.getElem_mem _)
      have hXi : (W.drop (p (ks.getD i 0) + a0)).take d = X := by
        rw [← hkiFin.1]
        exact hsegX kiFin hkiFin.2
      rw [hXi]
    rw [e1, hmapeq, hXlast]
  have hWdecomp : W = W.take (p (ks.getD 0 0) + a0) ++
      (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) ++
      W.drop (p (ks.getD (ks.length - 1) 0) + b0) := by
    have hfull := hdecomp (ks.length - 1) le_rfl
    calc W = W.take (p (ks.getD 0 0) + a0) ++ W.drop (p (ks.getD 0 0) + a0) := (List.take_append_drop _ _).symm
      _ = W.take (p (ks.getD 0 0) + a0) ++ ((((List.range (ks.length - 1)).map (fun i => (((W.drop (p (ks.getD i 0) + a0)).take d) ++ ((W.drop (p (ks.getD i 0) + b0)).take (p (ks.getD (i + 1) 0) + a0 - (p (ks.getD i 0) + b0)))))) ++ [((W.drop (p (ks.getD (ks.length - 1) 0) + a0)).take d)]).flatten ++ W.drop (p (ks.getD (ks.length - 1) 0) + b0)) := by rw [hfull]
      _ = W.take (p (ks.getD 0 0) + a0) ++ (((Gs.map (fun G => X ++ G)) ++ [X]).flatten) ++ W.drop (p (ks.getD (ks.length - 1) 0) + b0) := by rw [← hmid_eq, List.append_assoc]
  refine ⟨v, X, W.take (p (ks.getD 0 0) + a0), W.drop (p (ks.getD (ks.length - 1) 0) + b0), d, Gs,
    hd1, hdn, hXclosed, hXlen, hXsimple, ?_, ?_, ?_, ?_, hWdecomp⟩
  · -- wend s A = v
    have hposA' : pos s W (p (ks.getD 0 0) + a0) = v := by
      rw [← hkheadFin.1]
      exact hposA kheadFin hkheadFin.2
    show wend s (W.take (p (ks.getD 0 0) + a0)) = v
    have e : pos s W (p (ks.getD 0 0) + a0) = wend s (W.take (p (ks.getD 0 0) + a0)) := rfl
    rw [← e]
    exact hposA'
  · -- wend v B = wend s W
    have hposB' : pos s W (p (ks.getD (ks.length - 1) 0) + b0) = v := by
      rw [← hkFval]
      exact hposB kF hkFsub
    have h1 := wend_drop_pos s W (k := p (ks.getD (ks.length - 1) 0) + b0) (by
      have hw := hwinbound kF
      rw [hkFval] at hw
      omega)
    rw [hposB'] at h1
    exact h1
  · -- Gs.length + 1 = q
    rw [hGslen, hklen]
    omega
  · intro G hG
    exact ⟨hgap_closed G hG, hgap_dvd G hG⟩
