import Proofs.ConjAW_Ghost
import Proofs.ConjAW_Routes
import Proofs.ConjAW_Flood

namespace ConjAW

/-!
Connectivity criterion for general A, in pairing language
(`ConjAW_Glue`, `ConjAW_Routes.pairOfLinks`): monochromaticity via
`ConjAW_Color` holds iff every interface is Good and the two free
points differ. The equivalence between joins and Good (successive
flood filling iff the union is connected and the free points
differ) comes from the covering properties of flood filling.
When the free points coincide, Good is impossible (Glue.good_ne);
the converse is proved by flood filling.
-/

open Finset

variable {A d r : ℕ}

/-- Right interface pairing (applying `pairOfLinks` on the right
    half; the proof obligation is `pairingOfLinks_right`). -/
noncomputable def rightPairingW {A : ℕ} (hA : 2 ≤ A) (x : Bits) :
    Pairing (cutWidthW A) :=
  pairOfLinks (rightLinks A x) (cutWidthW A) (by unfold cutWidthW; omega) (pairingOfLinks_right hA x)

/-- Left interface pairing. -/
noncomputable def leftPairingW {A : ℕ} (hA : 2 ≤ A) (x : Bits) :
    Pairing (cutWidthW A) :=
  pairOfLinks (leftLinks A x) (cutWidthW A) (by unfold cutWidthW; omega) (pairingOfLinks_left hA x)

/-- Flood-filling propagates along a walk to its endpoint. -/
theorem flood_walk {p : Links} {w : ℕ} {X Y : Pairing w}
    (hedge : ∀ a b : Fin w, (U X Y).Adj a b →
      (a.val, b.val) ∈ p ∨ (b.val, a.val) ∈ p)
    {a b : Fin w} {P : (U X Y).Walk a b} (n : ℕ)
    (ha : (flood p n 1).testBit a.val = true) :
    (flood p (n + P.length) 1).testBit b.val = true := by
  induction P generalizing n with
  | nil => exact ha
  | cons hadj hrest ih =>
    rename_i a c b
    have hb : (flood p (n + 1) 1).testBit c.val = true := by
      rcases hedge a c hadj with h1 | h1
      · exact flood_edge p n a.val c.val h1 ha
      · exact flood_edge_symm p n a.val c.val h1 ha
    have hih := ih (n + 1) hb
    have hlen : n + 1 + hrest.length = n + (SimpleGraph.Walk.cons hadj hrest).length := by
      simp
      omega
    rw [hlen] at hih
    exact hih

/-- Reachability propagation: from a start with val=0, the endpoint
    bit is set after w steps. -/
theorem flood_reach_zero {p : Links} {w : ℕ} {X Y : Pairing w}
    (hedge : ∀ a b : Fin w, (U X Y).Adj a b →
      (a.val, b.val) ∈ p ∨ (b.val, a.val) ∈ p)
    {a b : Fin w} (ha0 : a.val = 0) (hreach : (U X Y).Reachable a b) :
    (flood p w 1).testBit b.val = true := by
  obtain ⟨P, hP⟩ := hreach.exists_isPath
  have hstart : (flood p 0 1).testBit a.val = true := by
    have h1 : (1 : ℕ).testBit 0 = true := by decide
    rwa [ha0]
  have hwalk := flood_walk hedge (P := P) 0 hstart
  rw [Nat.zero_add] at hwalk
  have hlenlt : P.length < Fintype.card (Fin w) := hP.length_lt
  rw [Fintype.card_fin] at hlenlt
  have hle : P.length ≤ w := by omega
  have htmp : (flood p (P.length + (w - P.length)) 1).testBit b.val = true :=
    flood_bit_add_mono p P.length (w - P.length) b.val hwalk
  have hidx : P.length + (w - P.length) = w := by omega
  rw [hidx] at htmp
  exact htmp

/-- `joins_iff_goodW`: verification under the revised interface. -/
theorem joins_iff_goodW {A : ℕ} (hA : 2 ≤ A) (x y : Bits) :
    compat A x y = true ↔
      Good (pairOfLinks (rightLinks A x) (cutWidthW A) (by unfold cutWidthW; omega)
              (pairingOfLinks_right hA x))
            (pairOfLinks (leftLinks A y) (cutWidthW A) (by unfold cutWidthW; omega)
              (pairingOfLinks_left hA y)) := by
  set w := cutWidthW A with hwdef
  have hwpos : 0 < w := by rw [hwdef]; unfold cutWidthW; omega
  set Xr := pairOfLinks (rightLinks A x) w hwpos
    (pairingOfLinks_right hA x) with hXdef
  set Yl := pairOfLinks (leftLinks A y) w hwpos
    (pairingOfLinks_left hA y) with hYdef
  set p := (rightLinks A x) ++ (leftLinks A y) with hpdef
  have hσr : ∀ i : Fin w, (Xr.σ i).val = mateOf (rightLinks A x) i.val :=
    fun i => pairSigma_val_of_bnd (pairingOfLinks_right hA x).hbnd i
  have hσl : ∀ i : Fin w, (Yl.σ i).val = mateOf (leftLinks A y) i.val :=
    fun i => pairSigma_val_of_bnd (pairingOfLinks_left hA y).hbnd i
  have hcount_r : ∀ s : ℕ,
      ((rightLinks A x).map fun e => [e.1, e.2]).flatten.count s ≤ 1 :=
    fun s => rightLinks_count_le_one x s
  have hcount_l : ∀ s : ℕ,
      ((leftLinks A y).map fun e => [e.1, e.2]).flatten.count s ≤ 1 :=
    fun s => stage_count_le_one y (A / 2) s
  have hbnd_r : ∀ u v : ℕ, (u, v) ∈ rightLinks A x →
      u ≤ 2 * (A / 2) ∧ v ≤ 2 * (A / 2) := by
    intro u v huv
    unfold rightLinks at huv
    obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp huv
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hbb := (stage_bound x.reverse (A / 2)).2 a b hab
    omega
  have hbnd_l : ∀ u v : ℕ, (u, v) ∈ leftLinks A y →
      u ≤ 2 * (A / 2) ∧ v ≤ 2 * (A / 2) := (stage_bound y (A / 2)).2
  have hfb : ∀ e ∈ p, e.1 < w ∧ e.2 < w := by
    intro e he
    rw [hpdef] at he
    cases e with
    | mk u v =>
      rw [List.mem_append] at he
      rcases he with he | he
      · have hb := hbnd_r u v he
        have hw' : w = 2 * (A / 2) + 1 := rfl
        constructor <;> omega
      · have hb := hbnd_l u v he
        have hw' : w = 2 * (A / 2) + 1 := rfl
        constructor <;> omega
  have hedgeU : ∀ a b : Fin w, (U Xr Yl).Adj a b →
      (a.val, b.val) ∈ p ∨ (b.val, a.val) ∈ p := by
    intro a b hadj
    rw [u_adj] at hadj
    obtain ⟨hneab, hσ⟩ := hadj
    rcases hσ with hσ | hσ
    · have hm : mateOf (rightLinks A x) a.val = b.val := by
        rw [← hσr a, hσ]
      have hne : mateOf (rightLinks A x) a.val ≠ a.val := by
        intro hh
        have hval : (Xr.σ a).val = a.val := by rw [hσr a]; exact hh
        have hfin : Xr.σ a = a := Fin.ext hval
        have hba : b = a := by rw [hσ]; exact hfin
        exact hneab hba.symm
      obtain ⟨u₁, v₁, huv, hcases⟩ := mateOf_mem_edge hcount_r hne
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hm] at huv
        exact Or.inl (List.mem_append_left _ huv)
      · rw [hm] at huv
        exact Or.inr (List.mem_append_left _ huv)
    · have hm : mateOf (leftLinks A y) a.val = b.val := by
        rw [← hσl a, hσ]
      have hne : mateOf (leftLinks A y) a.val ≠ a.val := by
        intro hh
        have hval : (Yl.σ a).val = a.val := by rw [hσl a]; exact hh
        have hfin : Yl.σ a = a := Fin.ext hval
        have hba : b = a := by rw [hσ]; exact hfin
        exact hneab hba.symm
      obtain ⟨u₁, v₁, huv, hcases⟩ := mateOf_mem_edge hcount_l hne
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hm] at huv
        exact Or.inl (List.mem_append_right _ huv)
      · rw [hm] at huv
        exact Or.inr (List.mem_append_right _ huv)
  have hedgeP : ∀ a b : Fin w, EdgeRel p a.val b.val →
      (U Xr Yl).Adj a b ∨ a = b := by
    intro a b hedge
    rcases hedge with h1 | h1
    · rw [hpdef, List.mem_append] at h1
      rcases h1 with h1 | h1
      · by_cases hab : a = b
        · exact Or.inr hab
        · left
          rw [u_adj]
          refine ⟨fun hh => hab hh, Or.inl ?_⟩
          apply Fin.ext
          rw [hσr a]
          exact (mateOf_of_mem_edge hcount_r h1 (fun hh => hab (Fin.ext hh))).symm
      · by_cases hab : a = b
        · exact Or.inr hab
        · left
          rw [u_adj]
          refine ⟨fun hh => hab hh, Or.inr ?_⟩
          apply Fin.ext
          rw [hσl a]
          exact (mateOf_of_mem_edge hcount_l h1 (fun hh => hab (Fin.ext hh))).symm
    · rw [hpdef, List.mem_append] at h1
      rcases h1 with h1 | h1
      · by_cases hab : a = b
        · exact Or.inr hab
        · left
          rw [u_adj]
          refine ⟨fun hh => hab hh, Or.inl ?_⟩
          apply Fin.ext
          rw [hσr a]
          have hmate := mateOf_of_mem_edge hcount_r h1 (fun hh => hab (Fin.ext hh.symm))
          have hinv := (pairingOfLinks_right hA x).hinv b.val b.isLt
          have h2 : mateOf (rightLinks A x) b.val = a.val := hmate
          rw [h2] at hinv
          exact hinv.symm
      · by_cases hab : a = b
        · exact Or.inr hab
        · left
          rw [u_adj]
          refine ⟨fun hh => hab hh, Or.inr ?_⟩
          apply Fin.ext
          rw [hσl a]
          have hmate := mateOf_of_mem_edge hcount_l h1 (fun hh => hab (Fin.ext hh.symm))
          have hinv := (pairingOfLinks_left hA y).hinv b.val b.isLt
          have h2 : mateOf (leftLinks A y) b.val = a.val := hmate
          rw [h2] at hinv
          exact hinv.symm
  constructor
  · -- compat → Good
    intro hcompat
    have hfull : ∀ t < w, (flood p w 1).testBit t = true := by
      have h := (flood_full_iff hwpos w hfb).mp (by
        unfold compat joins at hcompat
        exact hcompat)
      exact h
    intro a b
    -- The flood bit at a.val and flood_bit_reachable give EdgeRel 0 a.val;
    -- for a general a: spread the flood bit from 0 to a to get a walk, and
    -- joining a to b needs the bit at a.
    -- Actually it suffices: a true bit at a point implies EdgeRel
    -- reachability from 0, hence reachability from 0 in U.
    have ha : (flood p w 1).testBit a.val = true := hfull a.val a.isLt
    have hb : (flood p w 1).testBit b.val = true := hfull b.val b.isLt
    have hrel_a := flood_bit_reachable p w a.val ha
    have hrel_b := flood_bit_reachable p w b.val hb
    -- Translate ReflTransGen EdgeRel into U Reachable.
    have htrans : ∀ {s t : ℕ} (hs : s < w) (ht : t < w),
        Relation.ReflTransGen (EdgeRel p) s t →
        (U Xr Yl).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
      intro s t hs ht hrel
      induction hrel with
      | refl =>
        have hfin : (⟨s, hs⟩ : Fin w) = ⟨s, ht⟩ := Fin.ext rfl
        rw [hfin]
      | tail htail hstep ih =>
        rename_i c d
        have hc_lt : c < w := by
          have hb1 : ∀ e ∈ p, e.1 < w ∧ e.2 < w := hfb
          rcases hstep with hh | hh
          · exact (hb1 (c, d) hh).1
          · exact (hb1 (d, c) hh).2
        have hd_lt : d < w := by
          have hb1 : ∀ e ∈ p, e.1 < w ∧ e.2 < w := hfb
          rcases hstep with hh | hh
          · exact (hb1 (c, d) hh).2
          · exact (hb1 (d, c) hh).1
        have hstepU : (U Xr Yl).Adj ⟨c, hc_lt⟩ ⟨d, hd_lt⟩ ∨
            (⟨c, hc_lt⟩ : Fin w) = ⟨d, hd_lt⟩ := hedgeP _ _ hstep
        have hih : (U Xr Yl).Reachable ⟨s, hs⟩ ⟨c, hc_lt⟩ := ih hc_lt
        rcases hstepU with hadj | heq
        · have hfin : (⟨d, hd_lt⟩ : Fin w) = ⟨d, ht⟩ := Fin.ext rfl
          rw [← hfin]
          exact SimpleGraph.Reachable.trans hih ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
        · have hcd : c = d := congrArg Fin.val heq
          subst hcd
          have hfin : (⟨c, hc_lt⟩ : Fin w) = ⟨c, ht⟩ := Fin.ext rfl
          rw [← hfin]
          exact hih
    have h0a := htrans (s := 0) (t := a.val) hwpos a.isLt hrel_a
    have h0b := htrans (s := 0) (t := b.val) hwpos b.isLt hrel_b
    -- 0->a and 0->b give a->b, by symmetry.
    exact h0a.symm.trans h0b
  · -- Good → compat
    intro hgood
    have hfull : ∀ t < w, (flood p w 1).testBit t = true := by
      intro t ht
      have hreach := hgood ⟨0, hwpos⟩ ⟨t, ht⟩
      have ha0 : (⟨0, hwpos⟩ : Fin w).val = 0 := rfl
      exact flood_reach_zero hedgeU ha0 hreach
    unfold compat joins
    exact (flood_full_iff hwpos w hfb).mpr hfull

private theorem joinPair_const (hA : 2 ≤ A) (x y : Bits) (hc : compatW A x y)
    (f : ℕ → Bool) (hR : pairW (rightLinks A x) (cutWidthW A) f)
    (hL : pairW (leftLinks A y) (cutWidthW A) f) : ∀ i < cutWidthW A, f i = f 0 := by
  let X := rightPairingW hA x
  let Y := leftPairingW hA y
  have good : Good X Y := (joins_iff_goodW hA x y).mp hc
  have walk {a b} (p : (U X Y).Walk a b) : f a.val = f b.val := by
    induction p with
    | nil => rfl
    | @cons a c b e _ ih =>
      refine Eq.trans ?_ ih
      rcases (u_adj.mp e).2 with rfl | rfl
      · exact (hR _ a.isLt).trans (congrArg f (pairSigma_val_of_bnd (pairingOfLinks_right hA x).hbnd a)).symm
      · exact (hL _ a.isLt).trans (congrArg f (pairSigma_val_of_bnd (pairingOfLinks_left hA y).hbnd a)).symm
  intro i hi
  obtain ⟨p⟩ := good ⟨i, hi⟩ ⟨0, by omega⟩
  exact walk p

private theorem joinBad_witness (hA : 2 ≤ A) (x y : Bits) (bad : ¬ compatW A x y) :
    ∃ g : ℕ → Bool, pairW (rightLinks A x) (cutWidthW A) g ∧
      pairW (leftLinks A y) (cutWidthW A) g ∧
      g (freeOf (rightLinks A x) (cutWidthW A)) = false ∧
      g (freeOf (leftLinks A y) (cutWidthW A)) = false ∧ ∃ k < cutWidthW A, g k = true := by
  classical
  let w := cutWidthW A
  let X := rightPairingW hA x
  let Y := leftPairingW hA y
  let C := (U X Y).Reachable X.free
  have hx : C X.free := .refl _
  have close (P : Pairing w) (hp : P = X ∨ P = Y) (v : Fin w) : C v ↔ C (P.σ v) := by
    by_cases e : v = P.σ v
    · exact congrArg C e |>.to_iff
    have adj : (U X Y).Adj v (P.σ v) := u_adj.mpr ⟨e, hp.imp (fun h => by rw [h]) (fun h => by rw [h])⟩
    exact ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.reachable.symm⟩
  -- Each restricted involution has as many fixed points modulo two as the component.
  have parity (P : Pairing w) (hp : P = X ∨ P = Y) :
      Fintype.card {v // C v} ≡ (if C P.free then 1 else 0) [MOD 2] := by
    let s : {v // C v} → {v // C v} := fun v => ⟨P.σ v.val, (close P hp _).mp v.property⟩
    have inv : Function.Involutive s := fun v => Subtype.ext (P.hσinv v.val)
    have m := Equiv.Perm.card_fixedPoints_modEq (f := s) (p := 2) (n := 1)
      (Function.involutive_iff_iter_2_eq_id.mp inv)
    have fix (v : {v // C v}) : v ∈ Function.fixedPoints s ↔ v.val = P.free := by
      change s v = v ↔ _
      rw [← P.hfixed]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    refine m.trans (congrArg (fun n : ℕ => n % 2) ?_)
    split
    next h =>
      let u : {v // C v} := ⟨P.free, h⟩
      exact (Fintype.card_of_finset' {u} (fun v => by rw [mem_singleton, fix]; exact Subtype.ext_iff)).trans (card_singleton _)
    next h =>
      exact (Fintype.card_of_finset' ∅ (fun v => by
        rw [fix]; simp only [notMem_empty, false_iff]; exact fun e => h (e ▸ v.property))).trans card_empty
  have hy : C Y.free := by
    by_contra hn
    have m := (parity X (.inl rfl)).symm.trans (parity Y (.inr rfl))
    rw [if_pos hx, if_neg hn] at m
    exact absurd m (by decide)
  obtain ⟨k, hk⟩ : ∃ k, ¬ C k := by
    by_contra! all
    exact bad ((joins_iff_goodW hA x y).mpr (fun a b => (all a).symm.trans (all b)))
  let g (i : ℕ) := if h : i < w then decide (¬ C ⟨i,h⟩) else false
  have val (v : Fin w) : g v.val = decide (¬ C v) := dif_pos v.isLt
  have inv (P : Pairing w) (hp : P = X ∨ P = Y) (v : Fin w) : g v.val = g (P.σ v).val := by
    rw [val, val]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact not_congr (close P hp v))
  refine ⟨g, ?_, ?_, (val X.free).trans (by simp [hx]), (val Y.free).trans (by simp [hy]),
    k.val, k.isLt, (val k).trans (by simp [hk])⟩
  · intro i hi
    exact (inv X (.inl rfl) ⟨i,hi⟩).trans (congrArg g (pairSigma_val_of_bnd (pairingOfLinks_right hA x).hbnd ⟨i,hi⟩))
  · intro i hi
    exact (inv Y (.inr rfl) ⟨i,hi⟩).trans (congrArg g (pairSigma_val_of_bnd (pairingOfLinks_left hA y).hbnd ⟨i,hi⟩))

private theorem joinGoodW (hA : 2 ≤ A) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    {W : WordW A d} (h : legalW r W) (f : ℕ → ℕ → Bool)
    (p : ∀ x < d, portsW A (atW2 W x) (f x) (f ((x+r)%d))) :
    ∀ x < d, ∀ i < cutWidthW A, f x i = f 0 0 := by
  have same (x) (hx : x < d) : ∀ i < cutWidthW A, f x i = f x 0 := by
    let y := (x+(d-r))%d
    have hy : y < d := Nat.mod_lt _ (by omega)
    have e : (y+r)%d = x := by
      unfold y
      rw [Nat.mod_add_mod, show x+(d-r)+r = x+d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have b := (p y hy).2.1
    have n := h.2 y hy
    rw [e] at b n
    exact joinPair_const hA _ _ n _ b (p x hx).1
  have step (x) (hx : x < d) : f ((x+r)%d) 0 = f x 0 := by
    have e := (p x hx).2.2
    exact (same _ (Nat.mod_lt _ (by omega)) _ (rightPairingW hA (atW2 W x)).free.isLt).symm.trans
      (e.symm.trans (same x hx _ (leftPairingW hA (atW2 W x)).free.isLt))
  have orbit (k : ℕ) : f (k*r%d) 0 = f 0 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.mod_add_mod, step _ (Nat.mod_lt _ (by omega)), ih]
  intro x hx i hi
  obtain ⟨k,⟨_,e⟩,_⟩ := orbitW (A := A) hp hr hc hx
  exact (same x hx i hi).trans (e ▸ orbit k)

private theorem joinBadW (hA : 2 ≤ A) (W : WordW A d) {u : ℕ} (hu : u < d)
    (bad : ¬ compatW A (atW2 W u) (atW2 W ((u+r)%d))) :
    ∃ f : ℕ → ℕ → Bool, (∀ x < d, portsW A (atW2 W x) (f x) (f ((x+r)%d))) ∧
      f ((u+r)%d) (freeOf (leftLinks A (atW2 W ((u+r)%d))) (cutWidthW A)) = false ∧
      ∃ k < cutWidthW A, f ((u+r)%d) k = true := by
  let y := (u+r)%d
  obtain ⟨g, gr, gl, fr, fl, k⟩ := joinBad_witness hA _ _ bad
  let f (x : ℕ) := if x = y then g else fun _ => false
  have fy : f y = g := if_pos rfl
  refine ⟨f, ?_, by rw [fy]; exact fl, by rw [fy]; exact k⟩
  intro x hx
  have l : pairW (leftLinks A (atW2 W x)) (cutWidthW A) (f x) ∧
      f x (freeOf (leftLinks A (atW2 W x)) (cutWidthW A)) = false := by
    by_cases e : x = y
    · rw [e, fy]; exact ⟨gl, fl⟩
    · unfold f; rw [if_neg e]; exact ⟨fun _ _ => rfl, rfl⟩
  have b : pairW (rightLinks A (atW2 W x)) (cutWidthW A) (f ((x+r)%d)) ∧
      f ((x+r)%d) (freeOf (rightLinks A (atW2 W x)) (cutWidthW A)) = false := by
    by_cases e : (x+r)%d = y
    · have ex := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' r
        (show x+r ≡ u+r [MOD d] from e)) hx hu
      rw [e, fy, ex]; exact ⟨gr, fr⟩
    · unfold f; rw [if_neg e]; exact ⟨fun _ _ => rfl, rfl⟩
  exact ⟨l.1, b.1, l.2.trans b.2.symm⟩

/-- Monochromatic iff legal (corresponding to `w5_join`): forward
    by a patch witness at a bad interface (JoinBad, by per-interface
    three-colour relabelling in general form), backward by
    propagating the free-point colour along the return orbit
    (JoinGood). The interfaces are identified via
    `joins_iff_goodW`. -/
theorem joinW (hA : 2 ≤ A) (hd : 2 < d) (hp : 0 < r) (hr : r < d) (hc : Nat.Coprime r d)
    (W : WordW A d) (E : edgesW A d r) (h : shapeW r W) (he : repW W (masksW A) E) :
    monoW A d r E ↔ legalW r W := by
  have letter (x) (hx : x < d) : isS A (atW2 W x) ∨ atW2 W x = letterB A :=
    (lt_or_ge x (d-r)).imp (h x hx).1 (fun e => (h x hx).2 (not_lt.mpr e))
  have spec (x) (hx : x < d) : specsW A d r true x = shiftSpecsW A (decide (atW2 W x = letterB A)) := by
    have e : decide (atW2 W x = letterB A) = decide (d ≤ x+r) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro eq
        by_contra hn
        exact not_isS_boundary hA (eq ▸ (h x hx).1 (by omega))
      · intro le; exact (h x hx).2 (by omega)
    rw [e]; rfl
  have reads := rep_reads hA hp hr h he
  rw [colorW hA hp hr he.1 (t := true) (M := fun x => masksW A (atW2 W x)) reads]
  constructor
  · intro solid
    refine ⟨h, ?_⟩
    intro u hu
    by_contra bad
    obtain ⟨a, pa, free, k, hk, hit⟩ := joinBadW hA W hu bad
    choose f hf using fun x hx => extendW hA _ (letter x hx) _ _ (pa x hx)
    let F (x : ℕ) := if hx : x < d then f x hx else fun _ _ => false
    have start (x) (hx : x < d) : F x 0 = a x := by
      unfold F; rw [dif_pos hx]; exact (hf x hx).2.1
    have patch : patchW A d r true (fun x => masksW A (atW2 W x)) F := by
      intro x hx
      rw [spec x hx, start _ (Nat.mod_lt _ (by omega : 0 < d))]
      unfold F; rw [dif_pos hx]
      exact ⟨(hf x hx).1, (hf x hx).2.2⟩
    obtain ⟨c, sc⟩ := solid F patch
    have hy := Nat.mod_lt (u+r) (by omega : 0 < d)
    have s := sc _ hy
    rw [spec _ hy] at s
    let big := decide (atW2 W ((u+r)%d) = letterB A)
    have pos : 0 < (shiftSpecs A big).length := by rw [shiftSpecs_length hA]; omega
    obtain ⟨p, ep⟩ : ∃ p, (shiftSpecs A big)[0]? = some p := ⟨_, List.getElem?_eq_getElem pos⟩
    have q := s 0 p ep
    rw [start _ hy, shiftSpecs_head_bound hA big ep] at q
    have t := q k hk
    have z := q _ (leftPairingW hA (atW2 W ((u+r)%d))).free.isLt
    exact Bool.noConfusion (hit.symm.trans (t.trans (z.symm.trans free)))
  · intro legal F patch
    have len (x) (hx : x < d) : (masksW A (atW2 W x)).length =
        (shiftSpecsW A (decide (atW2 W x = letterB A))).length := by
      rw [← spec x hx]; exact (reads x hx).1
    have flat (x) (hx : x < d) : flatW (shiftSpecsW A (decide (atW2 W x = letterB A)))
        (masksW A (atW2 W x)) (F x) := by rw [← spec x hx]; exact (patch x hx).1
    have ports (x) (hx : x < d) : portsW A (atW2 W x) (F x 0) (F ((x+r)%d) 0) := by
      obtain ⟨l,b,t⟩ := letter_walks hA _ (letter x hx)
      rw [← (patch x hx).2]
      refine portsW_of_walkW _ _ (flat x hx) l ?_ ?_
      · rw [len x hx]; exact b
      · rw [len x hx]; exact sameCompW_symm t
    have same := joinGoodW hA hp hr hc legal (fun x => F x 0) ports
    refine ⟨F 0 0 0, ?_⟩
    intro x hx
    rw [spec x hx]
    refine interiorW hA _ (letter x hx) _ (flat x hx) _ (same x hx) ?_ ?_
    · rw [(patch x hx).2]; exact same _ (Nat.mod_lt _ (by omega))
    · intro k hk i hi
      rcases letter_touch hA _ (letter x hx) (k,i) hk hi with ⟨j,_,hj⟩ | ⟨j,_,hj⟩
      · exact .inl ⟨j, sameCompW_symm hj⟩
      · rw [len x hx]; exact .inr ⟨j, sameCompW_symm hj⟩

#print axioms joins_iff_goodW
#print axioms joinW
end ConjAW
