import Proofs.InclDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

open Incl

namespace InclUpperAux

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Position after k steps. -/
def pos (i : V) (l : List V) (k : Nat) : V := wend i (l.take k)

@[simp] theorem pos_zero (i : V) (l : List V) : pos i l 0 = i := rfl

theorem pos_length (i : V) (l : List V) : pos i l l.length = wend i l := by
  simp [pos]

theorem pos_succ (i : V) (l : List V) (a : Nat) (ha : a < l.length) :
    pos i l (a + 1) = l[a]'(ha) := by
  have e : l.take (a + 1) = l.take a ++ [l[a]'(ha)] := by
    rw [List.take_append_getElem ha]
  unfold pos
  rw [e, wend_append]
  simp [wend]
omit [DecidableEq V] [Fintype V] in
theorem take_add_eq (a b : Nat) (l : List V) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a =>
      simp only [List.take_succ_cons, List.drop_succ_cons, Nat.succ_add]
      rw [ih (a := a)]
      rfl

theorem pos_gap (i : V) (l : List V) {a m : Nat} (ham : a + m <= l.length) :
    pos i l (a + m) = wend (pos i l a) ((l.drop a).take m) := by
  unfold pos
  rw [take_add_eq, wend_append]
theorem wend_drop_pos (i : V) (l : List V) {k : Nat} (hk : k <= l.length) :
    wend (pos i l k) (l.drop k) = wend i l := by
  have h := pos_gap i l (a := k) (m := l.length - k) (by omega)
  have e : k + (l.length - k) = l.length := by omega
  rw [e, pos_length] at h
  have ht : (l.drop k).take (l.length - k) = l.drop k :=
    List.take_of_length_le (by simp [List.length_drop])
  rw [ht] at h
  exact h.symm

/-- Pigeonhole gives a shortest repeated pair on positions 0..m; it is simple. -/
theorem exists_min_repeat {m : Nat} (f : Nat → V) (hcard : Fintype.card V = m) :
    ∃ a b : Nat, a < b ∧ b <= m ∧ f a = f b ∧
      ∀ x y : Nat, a <= x → x < y → y < b → f x ≠ f y := by
  have hex : ∃ a b : Nat, a < b ∧ b <= m ∧ f a = f b := by
    have hmap : (Finset.univ : Finset (Fin (m + 1))).card > Fintype.card V := by
      simp [hcard]
    obtain ⟨x, _, y, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin (m + 1)))) (t := Finset.univ)
      (f := fun j : Fin (m + 1) => f j.val) hmap (fun j _ => Finset.mem_univ _)
    have hne2 : x.val ≠ y.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne2 with h | h
    · exact ⟨x.val, y.val, h, Nat.le_of_lt_succ y.isLt, heq⟩
    · exact ⟨y.val, x.val, h, Nat.le_of_lt_succ x.isLt, heq.symm⟩
  classical
  have hP : ∃ d : Nat, 0 < d ∧ ∃ a : Nat, a + d <= m ∧ f a = f (a + d) := by
    obtain ⟨a, b, hab, hb, heq⟩ := hex
    refine ⟨b - a, by omega, a, by omega, ?_⟩
    rwa [Nat.add_sub_cancel' (le_of_lt hab)]
  obtain ⟨hd0, ⟨a, ham2, heq2⟩⟩ := Nat.find_spec hP
  refine ⟨a, a + Nat.find hP, by omega, ham2, heq2, ?_⟩
  intro x y hax hxy hyb heqxy
  have hle := Nat.find_min' hP (m := y - x) ⟨by omega, x, by omega, by
    rwa [Nat.add_sub_cancel' (le_of_lt hxy)]⟩
  omega

theorem kept_append_closed_left {s : V} {p t : List V} (h : wend s p = s) :
    Kept s t (p ++ t) := by
  have h1 := Kept.append (kept_nil_of_closed h) (Kept.refl (wend s p) t)
  simpa using h1

theorem kept_append_closed_right {s : V} {t p : List V}
    (h : wend (wend s t) p = wend s t) : Kept s t (t ++ p) := by
  have h1 := Kept.append (Kept.refl s t) (kept_nil_of_closed h)
  simpa using h1

theorem kept_delSeg {s : V} {l : List V} {x y : Nat} (hxy : x <= y)
    (hy : y <= l.length) (hclosed : pos s l x = pos s l y) :
    Kept s (l.take x ++ l.drop y) l := by
  have hsegclosed : wend (pos s l x) ((l.drop x).take (y - x)) = pos s l x := by
    have h := pos_gap s l (a := x) (m := y - x) (by omega)
    rw [Nat.add_sub_cancel' hxy, ← hclosed] at h
    exact h.symm
  have hdrop : Kept (pos s l x) (l.drop y) (l.drop x) := by
    have hdecomp : l.drop x = (l.drop x).take (y - x) ++ l.drop y := by
      conv_lhs => rw [← List.take_append_drop (y - x) (l.drop x)]
      rw [List.drop_drop, Nat.add_sub_cancel' hxy]
    rw [hdecomp]
    exact kept_append_closed_left hsegclosed
  have h1 := Kept.append (Kept.refl s (l.take x)) hdrop
  rwa [List.take_append_drop] at h1

theorem length_delSeg {l : List V} {x y : Nat} (hxy : x <= y) (hy : y <= l.length) :
    (l.take x ++ l.drop y).length = l.length - (y - x) := by
  rw [List.length_append, List.length_take, List.length_drop,
    min_eq_left (le_trans hxy hy)]
  omega
theorem exists_segment_sum_dvd {d : Nat} (hd : 0 < d) (l : List Nat) (hl : l.length = d) :
    ∃ a b : Nat, a < b ∧ b <= d ∧ d ∣ ((l.drop a).take (b - a)).sum := by
  haveI : NeZero d := ⟨by omega⟩
  have hmap : (Finset.univ : Finset (Fin (d + 1))).card > Fintype.card (ZMod d) := by
    simp [ZMod.card]
  obtain ⟨x, _, y, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin (d + 1)))) (t := Finset.univ)
    (f := fun j : Fin (d + 1) => ((l.take j.val).sum : ZMod d)) hmap
    (fun j _ => Finset.mem_univ _)
  have hne2 : x.val ≠ y.val := fun h => hne (Fin.ext h)
  have key : ∀ u v : Fin (d + 1), u.val < v.val →
      (((l.take u.val).sum : ZMod d) = ((l.take v.val).sum : ZMod d)) →
      ∃ a b : Nat, a < b ∧ b <= d ∧ d ∣ ((l.drop a).take (b - a)).sum := by
    intro u v huv heq
    refine ⟨u.val, v.val, huv, Nat.le_of_lt_succ v.isLt, ?_⟩
    have hseg : (l.take v.val).sum =
        (l.take u.val).sum + ((l.drop u.val).take (v.val - u.val)).sum := by
      have e : l.take v.val = l.take u.val ++ (l.drop u.val).take (v.val - u.val) := by
        have h := take_add_eq u.val (v.val - u.val) l
        rwa [Nat.add_sub_cancel' (le_of_lt huv)] at h
      rw [e, List.sum_append]
    have hcast : (((l.drop u.val).take (v.val - u.val)).sum : ZMod d) = 0 := by
      have hh := congrArg (Nat.cast (R := ZMod d)) hseg
      rw [Nat.cast_add] at hh
      rw [← heq] at hh
      have h0 : (((l.take u.val).sum : ZMod d)) + (((l.drop u.val).take (v.val - u.val)).sum : ZMod d) = (((l.take u.val).sum : ZMod d)) + 0 := by simpa using hh.symm
      exact add_left_cancel h0
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rcases lt_or_gt_of_ne hne2 with h | h
  · exact key x y h heq
  · exact key y x h heq.symm

theorem sum_le_length_mul (l : List Nat) (n : Nat) (h : ∀ x ∈ l, x <= n) :
    l.sum <= l.length * n := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (by simp)
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

theorem one_le_sum (l : List Nat) (h : ∀ x ∈ l, 1 <= x) (hne : l ≠ []) :
    1 <= l.sum := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha := h a (by simp)
    simp only [List.sum_cons]
    omega

/-- Replace each block by rep applied at its running start vertex. -/
def delBlocks (rep : V → List V → List V) (s : V) : List (List V) → List V
  | [] => []
  | b :: bs => rep s b ++ delBlocks rep (wend s b) bs

/-- Deleted lengths of blocks, with running starts. -/
def blockLens (ℓ : V → List V → Nat) (s : V) : List (List V) → List Nat
  | [] => []
  | b :: bs => ℓ s b :: blockLens ℓ (wend s b) bs

theorem kept_delBlocks {rep : V → List V → List V} (blocks : List (List V)) (s : V)
    (hrep : ∀ t b, b ∈ blocks → Kept t (rep t b) b) :
    Kept s (delBlocks rep s blocks) blocks.flatten := by
  induction blocks generalizing s with
  | nil => exact Kept.refl s []
  | cons b bs ih =>
    have hb := hrep s b (by simp)
    have ht := ih (s := wend s b) (fun t b' hb' => hrep t b' (List.mem_cons_of_mem b hb'))
    have h1 := Kept.append hb ht
    simpa [delBlocks] using h1

theorem sum_blockLens_le {ℓ : V → List V → Nat} (blocks : List (List V)) (s : V)
    (hℓb : ∀ t b, b ∈ blocks → ℓ t b <= b.length) :
    (blockLens ℓ s blocks).sum <= blocks.flatten.length := by
  induction blocks generalizing s with
  | nil => simp [blockLens]
  | cons b bs ih =>
    have hb := hℓb s b (by simp)
    have ht := ih (s := wend s b) (fun t b' hb' => hℓb t b' (List.mem_cons_of_mem b hb'))
    simp only [blockLens, List.flatten_cons, List.length_append, List.sum_cons]
    omega

theorem length_delBlocks {rep : V → List V → List V} {ℓ : V → List V → Nat}
    (blocks : List (List V)) (s : V)
    (hℓb : ∀ t b, b ∈ blocks → ℓ t b <= b.length)
    (hlen : ∀ t b, b ∈ blocks → (rep t b).length = b.length - ℓ t b) :
    (delBlocks rep s blocks).length =
      blocks.flatten.length - (blockLens ℓ s blocks).sum := by
  induction blocks generalizing s with
  | nil => simp [delBlocks, blockLens]
  | cons b bs ih =>
    have hb1 := hℓb s b (by simp)
    have hb2 := hlen s b (by simp)
    have ht := ih (s := wend s b) (fun t b' hb' => hℓb t b' (List.mem_cons_of_mem b hb'))
      (fun t b' hb' => hlen t b' (List.mem_cons_of_mem b hb'))
    have hsumB := sum_blockLens_le bs (wend s b)
      (fun t b' hb' => hℓb t b' (List.mem_cons_of_mem b hb'))
    simp only [delBlocks, blockLens, List.flatten_cons, List.length_append, List.sum_cons]
    omega

theorem blockLens_append (ℓ : V → List V → Nat) (s : V) (xs ys : List (List V)) :
    blockLens ℓ s (xs ++ ys) =
      blockLens ℓ s xs ++ blockLens ℓ (wend s xs.flatten) ys := by
  induction xs generalizing s with
  | nil => simp [blockLens]
  | cons b bs ih =>
    simp only [List.cons_append, blockLens, List.flatten_cons, wend_append, List.cons_append,
      ih]

theorem blockLens_length (ℓ : V → List V → Nat) (s : V) (blocks : List (List V)) :
    (blockLens ℓ s blocks).length = blocks.length := by
  induction blocks generalizing s with
  | nil => rfl
  | cons b bs ih => simp [blockLens, ih]

theorem exists_of_mem_blockLens {ℓ : V → List V → Nat} {s : V} {blocks : List (List V)}
    {x : Nat} (hx : x ∈ blockLens ℓ s blocks) :
    ∃ b ∈ blocks, ∃ t : V, x = ℓ t b := by
  induction blocks generalizing s with
  | nil => simp [blockLens] at hx
  | cons b bs ih =>
    simp only [blockLens, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨b, by simp, s, rfl⟩
    · obtain ⟨b', hb', t, ht⟩ := ih hx
      exact ⟨b', List.mem_cons_of_mem b hb', t, ht⟩

theorem kept_replace_blocks {rep : V → List V → List V} {ℓ : V → List V → Nat}
    {s : V} {blocks pre sel post : List (List V)}
    (hdecomp : blocks = pre ++ sel ++ post)
    (hrep : ∀ t b, b ∈ sel → Kept t (rep t b) b)
    (hlen : ∀ t b, b ∈ sel → ℓ t b <= b.length ∧ (rep t b).length = b.length - ℓ t b) :
    ∃ l' : List V, Kept s l' blocks.flatten ∧
      l'.length = blocks.flatten.length - (blockLens ℓ (wend s pre.flatten) sel).sum ∧
      blockLens ℓ (wend s pre.flatten) sel =
        ((blockLens ℓ s blocks).drop pre.length).take sel.length := by
  refine ⟨pre.flatten ++ delBlocks rep (wend s pre.flatten) sel ++ post.flatten, ?_, ?_, ?_⟩
  · have hflat : blocks.flatten =
        (pre.flatten ++ sel.flatten) ++ post.flatten := by
      rw [hdecomp]; simp [List.flatten_append, List.append_assoc]
    have h1 := Kept.append (Kept.refl s pre.flatten)
      (kept_delBlocks sel (wend s pre.flatten) hrep)
    have h2 := Kept.append h1 (Kept.refl _ post.flatten)
    rw [hflat]
    exact h2
  · have hflat : blocks.flatten =
        (pre.flatten ++ sel.flatten) ++ post.flatten := by
      rw [hdecomp]; simp [List.flatten_append, List.append_assoc]
    have hd := length_delBlocks sel (wend s pre.flatten)
      (fun t b hb => (hlen t b hb).1) (fun t b hb => (hlen t b hb).2)
    have hsumbound := sum_blockLens_le sel (wend s pre.flatten)
      (fun t b hb => (hlen t b hb).1)
    simp only [List.length_append]
    rw [hd, hflat]
    simp only [List.length_append]
    omega
  · have hBL : blockLens ℓ s blocks =
        blockLens ℓ s pre ++ (blockLens ℓ (wend s pre.flatten) sel ++
          blockLens ℓ (wend (wend s pre.flatten) sel.flatten) post) := by
      rw [hdecomp, blockLens_append, blockLens_append]
      simp only [List.flatten_append, wend_append, List.append_assoc]
    rw [hBL]
    simp [blockLens_length, List.drop_append_of_le_length, List.take_append_of_le_length]

theorem pairwise_map_sub_of_le {l : List Nat} {c : Nat} (hc : ∀ x ∈ l, c <= x)
    (hp : l.Pairwise (· < ·)) : (l.map (· - c)).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons]
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨?_, ih (fun x hx => hc x (List.mem_cons_of_mem a hx)) hp.2⟩
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have ha : c <= a := hc a (by simp)
    have hay : a < y := hp.1 y hy
    omega

def chunkBlocks (n : Nat) (l : List V) (k : Nat) : List (List V) :=
  (List.range k).map (fun i => (l.drop (i * n)).take n)

theorem chunkBlocks_length (n : Nat) (l : List V) (k : Nat) :
    (chunkBlocks n l k).length = k := by simp [chunkBlocks]

theorem flatten_chunkBlocks (n : Nat) (l : List V) (k : Nat) (hk : k * n <= l.length) :
    (chunkBlocks n l k).flatten = l.take (k * n) := by
  induction k generalizing l with
  | zero => simp [chunkBlocks]
  | succ k ih =>
    have e : (k + 1) * n = k * n + n := by ring
    have hk1 : k * n <= l.length := by omega
    have hmap : chunkBlocks n l (k + 1) = chunkBlocks n l k ++ [(l.drop (k * n)).take n] := by
      simp only [chunkBlocks, List.range_succ, List.map_append, List.map_singleton]
    rw [hmap]
    simp only [List.flatten_append, List.flatten_singleton]
    rw [ih l hk1, e, take_add_eq]

theorem length_mem_chunkBlocks {n : Nat} {l : List V} {k : Nat} {b : List V}
    (hk : k * n <= l.length) (hb : b ∈ chunkBlocks n l k) : b.length = n := by
  simp only [chunkBlocks, List.mem_map, List.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  rw [List.length_take, List.length_drop]
  have h1 : (i + 1) * n <= l.length := le_trans (Nat.mul_le_mul_right n (by omega)) hk
  have h2 : (i + 1) * n = i * n + n := by ring
  exact min_eq_left (by omega)

theorem length_flatten_eq_mul {blocks : List (List V)} {n : Nat}
    (h : ∀ b ∈ blocks, b.length = n) :
    blocks.flatten.length = blocks.length * n := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (fun b' hb' => h b' (List.mem_cons_of_mem b hb'))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hb, ht, Nat.add_mul]
    omega

def repList (x : List V) (t : Nat) : List V := (List.replicate t x).flatten

@[simp] theorem repList_zero (x : List V) : repList x 0 = [] := rfl

theorem repList_succ (x : List V) (t : Nat) : repList x (t + 1) = x ++ repList x t := by
  simp [repList, List.replicate_succ]

theorem length_repList (x : List V) (t : Nat) : (repList x t).length = t * x.length := by
  induction t with
  | zero => simp [repList]
  | succ t ih =>
    rw [repList_succ, List.length_append, ih, Nat.succ_mul]
    omega

theorem repList_succ' (x : List V) (t : Nat) :
    repList x (t + 1) = repList x t ++ x := by
  induction t with
  | zero => simp [repList, repList_succ]
  | succ t ih =>
    rw [repList_succ, ih, ← List.append_assoc, ← repList_succ, ih]

theorem repList_add (x : List V) (s t : Nat) :
    repList x (s + t) = repList x s ++ repList x t := by
  induction t with
  | zero => simp [repList]
  | succ t ih =>
    rw [Nat.add_succ, repList_succ', ih, repList_succ', List.append_assoc]

theorem wend_repList {v : V} {x : List V} (h : wend v x = v) (t : Nat) :
    wend v (repList x t) = v := by
  induction t with
  | zero => simp [repList]
  | succ t ih => rw [repList_succ, wend_append, h, ih]

theorem exists_seg_choice (n : Nat) (hcard : Fintype.card V = n) :
    ∃ SA SB : V → List V → Nat, ∀ s b, b.length = n →
      SA s b < SB s b ∧ SB s b <= n ∧ pos s b (SA s b) = pos s b (SB s b) ∧
        (∀ x y : Nat, SA s b <= x → x < y → y < SB s b →
          pos s b x ≠ pos s b y) := by
  have hex : ∀ (s : V) (b : List V), ∃ x y : Nat, b.length = n →
      x < y ∧ y <= n ∧ pos s b x = pos s b y ∧
        (∀ x' y' : Nat, x <= x' → x' < y' → y' < y → pos s b x' ≠ pos s b y') := by
    intro s b
    by_cases hb : b.length = n
    · obtain ⟨a, b2, hab, hb2, hpos, hmin⟩ := exists_min_repeat (pos s b) hcard
      exact ⟨a, b2, fun _ => ⟨hab, hb2, hpos, hmin⟩⟩
    · exact ⟨0, 0, fun h => absurd h hb⟩
  choose SA SB hSB using hex
  exact ⟨SA, SB, hSB⟩

def mkRep (SA SB : V → List V → Nat) (n : Nat) (s : V) (b : List V) : List V :=
  if b.length = n then b.take (SA s b) ++ b.drop (SB s b) else b

def mkLen (SA SB : V → List V → Nat) (n : Nat) (s : V) (b : List V) : Nat :=
  if b.length = n then SB s b - SA s b else 0

theorem mkRep_spec {SA SB : V → List V → Nat} {n : Nat}
    (hseg : ∀ s b, b.length = n →
      SA s b < SB s b ∧ SB s b <= n ∧ pos s b (SA s b) = pos s b (SB s b) ∧
        (∀ x y : Nat, SA s b <= x → x < y → y < SB s b →
          pos s b x ≠ pos s b y))
    {s : V} {b : List V} (hb : b.length = n) :
    Kept s (mkRep SA SB n s b) b ∧
      (mkRep SA SB n s b).length = b.length - mkLen SA SB n s b ∧
      1 <= mkLen SA SB n s b ∧ mkLen SA SB n s b <= n ∧
      (∀ x y : Nat, SA s b <= x → x < y → y < SB s b → pos s b x ≠ pos s b y) := by
  obtain ⟨h1, h2, h3, h4⟩ := hseg s b hb
  have hle : SA s b <= SB s b := le_of_lt h1
  have hy : SB s b <= b.length := by rw [hb]; exact h2
  simp only [mkRep, mkLen, if_pos hb]
  refine ⟨kept_delSeg hle hy h3, ?_, by omega, by omega, h4⟩
  rw [length_delSeg hle hy, hb]

end InclUpperAux
