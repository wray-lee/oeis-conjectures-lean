import Proofs.ConjAW_Spec
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ConjAW

theorem strings_nodup (n k : ℕ) : (strings n k).Nodup := by
  induction n generalizing k with
  | zero => rw [strings]; split <;> simp
  | succ n ih =>
    rw [strings, List.nodup_append]
    refine ⟨(ih k).map (by intro a b h; simpa using h), ?_, ?_⟩
    · split
      · simp
      · exact (ih _).map (by intro a b h; simpa using h)
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      split <;> simp

#print axioms strings_nodup
private theorem uniqueKeys (xs : List Links) : xs.eraseDups.Nodup := by
  suffices ∀ ys : List Links, ys.Nodup → (List.eraseDupsBy.loop (· == ·) xs ys).Nodup from
    this [] (by simp)
  induction xs with
  | nil => intro ys hy; simpa [List.eraseDupsBy.loop] using hy
  | cons x xs ih =>
    intro ys hy
    rw [List.eraseDupsBy.loop]
    split
    · exact ih _ hy
    · next h =>
      apply ih
      refine List.nodup_cons.mpr ⟨fun hx => ?_, hy⟩
      have ht : ys.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
      simp_all

open Finset

theorem groupKeys (xs : List Bits) (hn : xs.Nodup) (key : Bits → Links)
    (f : Bits → ℕ) (P : Links → Bool) :
    (((xs.map key).eraseDups).map fun p => if P p then
      ((xs.filter fun x => key x == p).map f).sum else 0).sum =
    (xs.map fun x => if P (key x) then f x else 0).sum := by
  rw [← List.sum_toFinset _ (uniqueKeys _), ← List.sum_toFinset _ hn]
  let ks := (xs.map key).eraseDups.toFinset
  calc
    _ = ∑ p ∈ ks, ∑ x ∈ xs.toFinset, if key x = p then (if P p then f x else 0) else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← List.sum_toFinset _ (hn.filter _)]
      have he : (xs.filter fun x => key x == p).toFinset = xs.toFinset.filter (fun x => key x = p) := by
        ext; simp
      rw [he, sum_filter]
      cases h : P p <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      have hk : key x ∈ ks := by
        simp only [ks, List.mem_toFinset, List.mem_eraseDups]
        exact List.mem_map_of_mem (List.mem_toFinset.mp hx)
      simp [hk]

#print axioms groupKeys

def score (A h : ℕ) (P : Links → Bool) :=
  ((weights A h).map fun (p,k) => if P p then k else 0).sum

theorem score_succ (A h : ℕ) (P : Links → Bool) :
    score A (h+1) P = ((strings (2*A-1) (A-1)).map fun x =>
      if P (rightLinks A x) then score A h (fun p => joins A p (leftLinks A x)) else 0).sum := by
  unfold score
  rw [weights]
  simp only [advance, List.map_map, Function.comp_def]
  exact groupKeys _ (strings_nodup _ _) (rightLinks A)
    (fun x => score A h (fun p => joins A p (leftLinks A x))) P

#print axioms score_succ

private theorem mem_ite_empty_right {α : Type} {s : Finset α} {x : α} {p : Prop} [Decidable p] :
    x ∈ (if p then s else ∅) ↔ p ∧ x ∈ s := by split <;> simp_all

private def paths (A : ℕ) : ℕ → Bits → Finset (List Bits)
  | 0, y => if compat A (boundary A) y then {[]} else ∅
  | h+1, y => (strings (2*A-1) (A-1)).toFinset.biUnion fun x =>
      if compat A x y then (paths A h x).image (· ++ [x]) else ∅

private theorem paths_count (A h : ℕ) (y : Bits) :
    (paths A h y).card = score A h (fun p => joins A p (leftLinks A y)) := by
  induction h generalizing y with
  | zero => cases he : joins A (rightLinks A (boundary A)) (leftLinks A y) <;> simp [paths, score, weights, compat, he]
  | succ h ih =>
    rw [paths, score_succ, ← List.sum_toFinset _ (strings_nodup _ _), card_biUnion]
    · apply sum_congr rfl
      intro x _
      unfold compat
      split
      · rw [card_image_of_injective _ (by intro a b e; simpa using e), ih]
      · simp
    · intro x _ z _ hxz
      apply disjoint_left.mpr
      intro s hs ht
      simp only [mem_ite_empty_right, mem_image] at hs ht
      obtain ⟨_, a, _, rfl⟩ := hs
      obtain ⟨_, b, _, e⟩ := ht
      exact hxz (by simpa using congrArg List.getLast? e.symm)

private theorem paths_mem (A h : ℕ) (y : Bits) (s : List Bits) :
    s ∈ paths A h y ↔ s.length = h ∧ (∀ x ∈ s, x ∈ strings (2*A-1) (A-1)) ∧
      (boundary A :: (s ++ [y])).IsChain (fun x z => compat A x z = true) := by
  induction h generalizing s y with
  | zero =>
    cases s <;> simp [paths, mem_ite_empty_right, List.isChain_cons_cons, and_comm]
  | succ h ih =>
    rw [paths, mem_biUnion]
    constructor
    · rintro ⟨x,hx,hs⟩
      rw [mem_ite_empty_right, mem_image] at hs
      obtain ⟨hc,t,ht,rfl⟩ := hs
      obtain ⟨hl,hm,hc'⟩ := (ih x t).mp ht
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro z hz
        simp only [List.mem_append,List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hm z hz
        · exact List.mem_toFinset.mp hx
      · simpa [List.isChain_cons_append_cons_cons] using And.intro hc' hc
    · induction s using List.reverseRecOn with
      | nil => simp
      | append_singleton t x _ =>
        simp only [List.length_append, List.length_singleton, Nat.succ.injEq, List.append_assoc,
          List.singleton_append, List.isChain_cons_append_cons_cons, List.isChain_singleton, and_true]
        rintro ⟨hl,hm,hc,hxy⟩
        refine ⟨x,List.mem_toFinset.mpr (hm x (by simp)), mem_ite_empty_right.mpr ⟨hxy,mem_image.mpr ⟨t,?_,rfl⟩⟩⟩
        exact (ih x t).mpr ⟨hl,fun z hz => hm z (by simp [hz]),hc⟩

#print axioms paths_count
#print axioms paths_mem

theorem chains_ncard (A h : ℕ) :
    {s : List Bits | s.length = h ∧ (∀ x ∈ s, x ∈ strings (2*A-1) (A-1)) ∧
      (boundary A :: (s ++ [boundary A])).IsChain (fun x y => compat A x y = true)}.ncard = gA A h := by
  have he : (↑(paths A h (boundary A)) : Set (List Bits)) =
      {s | s.length = h ∧ (∀ x ∈ s, x ∈ strings (2*A-1) (A-1)) ∧
      (boundary A :: (s ++ [boundary A])).IsChain (fun x y => compat A x y = true)} := by
    ext s; exact paths_mem A h _ s
  rw [← he, Set.ncard_coe_finset]
  exact paths_count A h _

#print axioms chains_ncard
end ConjAW
