import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

namespace Leaper
open Finset

def indepSets (T r : ℕ) := (range T).powerset.filter fun S => ∀ s ∈ S, s + r ∉ S

def L (T r c : ℕ) := ((range T).filter fun s => s % r = c).card

variable {T r c : ℕ}

theorem mem_indepSets {S : Finset ℕ} : S ∈ indepSets T r ↔
    (∀ s ∈ S, s < T) ∧ ∀ s ∈ S, s + r ∉ S := by
  simp [indepSets, Finset.subset_iff]

theorem indepSets_path (n : ℕ) : (indepSets n 1).card = Nat.fib (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih jh =>
    have h : indepSets (n+2) 1 = indepSets (n+1) 1 ∪
        (indepSets n 1).image (insert (n+1)) := by
      ext S
      rw [mem_union, mem_image, mem_indepSets, mem_indepSets]
      constructor
      · rintro ⟨a,b⟩
        by_cases e : n+1 ∈ S
        · right
          refine ⟨S.erase (n+1), mem_indepSets.mpr ⟨?_,?_⟩, insert_erase e⟩
          · intro x hx
            obtain ⟨ne,hx⟩ := mem_erase.mp hx
            have := a x hx
            have hn : x ≠ n := by rintro rfl; exact b x (mem_of_mem_erase hx) e
            omega
          · exact fun x hx hy => b x (mem_of_mem_erase hx) (mem_of_mem_erase hy)
        · left
          exact ⟨fun x hx => lt_of_le_of_ne (Nat.le_of_lt_succ (a x hx)) (by grind), b⟩
      · rintro (⟨a,b⟩ | ⟨U,hu,rfl⟩)
        · exact ⟨fun x hx => Nat.lt_succ_of_lt (a x hx), b⟩
        · obtain ⟨a,b⟩ := mem_indepSets.mp hu
          simp only [mem_insert]
          grind
    have hn : ∀ S ∈ indepSets n 1, n+1 ∉ S := fun S hs he => by
      have := (mem_indepSets.mp hs).1 _ he
      omega
    rw [h, card_union_of_disjoint, card_image_of_injOn, ih, jh, add_comm]
    · exact Nat.fib_add_two.symm
    · intro S hs U hu eq
      simpa [hn S hs, hn U hu] using congrArg (fun A : Finset ℕ => A.erase (n+1)) eq
    · rw [disjoint_left]
      intro S hs he
      obtain ⟨U,_,rfl⟩ := mem_image.mp he
      exact lt_irrefl _ ((mem_indepSets.mp hs).1 _ (mem_insert_self _ _))

private def len (T r c : ℕ) := if c < T % r then T / r + 1 else T / r

private theorem bound (hc : c < r) (i : ℕ) : c + r*i < T ↔ i < len T r c := by
  have a := Nat.mod_add_div T r
  have b := Nat.mod_lt T (show 0 < r by omega)
  unfold len
  rcases lt_trichotomy i (T/r) with h|h|h
  · have := Nat.mul_le_mul_left r h
    rw [Nat.mul_succ] at this
    split <;> omega
  · subst i; split <;> omega
  · have := Nat.mul_le_mul_left r h
    rw [Nat.mul_succ] at this
    split <;> omega

theorem L_eq (T : ℕ) (hc : c < r) : L T r c = if c < T % r then T/r+1 else T/r := by
  change _ = len T r c
  unfold L
  symm
  calc
    _ = (range (len T r c)).card := (card_range _).symm
    _ = _ := by
      refine card_bij (fun i _ => c+r*i) ?_ ?_ ?_
      · intro i hi
        simp [bound hc, mem_range.mp hi, Nat.mod_eq_of_lt hc]
      · intro i _ j _ eq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (Nat.add_left_cancel eq)
      · intro x hx
        simp only [mem_filter, mem_range] at hx
        have e := Nat.mod_add_div x r
        rw [hx.2] at e
        exact ⟨x/r, mem_range.mpr ((bound hc _).mp (e.symm ▸ hx.1 : c+r*(x/r) < T)), e⟩

private def parts (T r c : ℕ) := (indepSets T r).filter fun S => ∀ x ∈ S, x % r = c

private theorem part_card (T : ℕ) (hc : c < r) : (parts T r c).card = Nat.fib (L T r c + 2) := by
  rw [L_eq T hc, ← indepSets_path]
  symm
  let f := fun i => c+r*i
  have inj : Function.Injective f := fun _ _ e =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (Nat.add_left_cancel e)
  have mem_image_of_mem_iff (_ : Function.Injective f) {i : ℕ} {S : Finset ℕ} :
      f i ∈ S.image f ↔ i ∈ S := by simp [mem_image, inj.eq_iff]
  have step (i) : f (i+1) = f i + r := by simp [f, Nat.mul_succ, add_assoc]
  refine card_bij (fun S _ => S.image f) ?_ ?_ ?_
  · intro S hs
    obtain ⟨a,b⟩ := mem_indepSets.mp hs
    refine mem_filter.mpr ⟨mem_indepSets.mpr ⟨?_,?_⟩,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (bound hc i).mpr (a i hi)
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [← step, mem_image_of_mem_iff inj]
      exact b i hi
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      simp [f, Nat.mod_eq_of_lt hc]
  · intro S _ U _ eq
    ext i
    rw [← mem_image_of_mem_iff inj, eq, mem_image_of_mem_iff inj]
  · intro S hs
    obtain ⟨hs,p⟩ := mem_filter.mp hs
    obtain ⟨a,b⟩ := mem_indepSets.mp hs
    refine ⟨(range (len T r c)).filter (fun i => f i ∈ S), mem_indepSets.mpr ⟨?_,?_⟩,?_⟩
    · exact fun _ hi => mem_range.mp (mem_filter.mp hi).1
    · intro i hi hj
      exact b _ (mem_filter.mp hi).2 (step i ▸ (mem_filter.mp hj).2)
    · ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        have e := Nat.mod_add_div x r
        rw [p x hx] at e
        exact mem_image.mpr ⟨x/r, mem_filter.mpr ⟨mem_range.mpr ((bound hc _).mp
          (by rw [e]; exact a _ hx)), by change c+r*(x/r) ∈ S; rw [e]; exact hx⟩, e⟩

theorem indepSets_card (T : ℕ) (hr : 0 < r) :
    (indepSets T r).card = ∏ c ∈ range r, Nat.fib (L T r c + 2) := by
  classical
  calc
    _ = ((range r).pi (parts T r)).card := by
      refine card_bij (fun S _ c _ => S.filter fun x => x % r = c) ?_ ?_ ?_
      · intro S hs
        obtain ⟨a,b⟩ := mem_indepSets.mp hs
        exact mem_pi.mpr fun c _ => mem_filter.mpr ⟨mem_indepSets.mpr
          ⟨fun x hx => a x (mem_filter.mp hx).1,
           fun x hx hy => b x (mem_filter.mp hx).1 (mem_filter.mp hy).1⟩,
           fun _ hx => (mem_filter.mp hx).2⟩
      · intro S _ U _ eq
        ext x
        simpa using congrArg (fun A : Finset ℕ => x ∈ A)
          (congrFun (congrFun eq (x%r)) (mem_range.mpr (Nat.mod_lt x hr)))
      · intro g hg
        have h := mem_pi.mp hg
        let G := fun x : ℕ => g (x%r) (mem_range.mpr (Nat.mod_lt x hr))
        have hg' (x) := mem_indepSets.mp (mem_filter.mp (h (x%r)
          (mem_range.mpr (Nat.mod_lt x hr)))).1
        refine ⟨(range T).filter (fun x => x ∈ G x), mem_indepSets.mpr ⟨?_,?_⟩,?_⟩
        · exact fun _ hx => mem_range.mp (mem_filter.mp hx).1
        · intro x hx hy
          have e : G (x+r) = G x := by simp [G]
          exact (hg' x).2 x (mem_filter.mp hx).2 (by change x+r ∈ G x; rw [← e]; exact (mem_filter.mp hy).2)
        · funext c hc
          ext x
          simp only [mem_filter, mem_range]
          have p := mem_filter.mp (h c hc)
          by_cases e : x%r = c
          · subst c
            exact ⟨fun hx => hx.1.2, fun hx => ⟨⟨(hg' x).1 _ hx,hx⟩,rfl⟩⟩
          · exact ⟨fun hx => (e hx.2).elim, fun hx => (e (p.2 x hx)).elim⟩
    _ = _ := by rw [card_pi]; exact prod_congr rfl fun _ hc => part_card T (mem_range.mp hc)

theorem indepSets_card_closed (T : ℕ) (hr : 0 < r) :
    (indepSets T r).card = Nat.fib (T/r+3) ^ (T%r) * Nat.fib (T/r+2) ^ (r-T%r) := by
  have sub : range (T%r) ⊆ range r := range_mono (Nat.mod_lt T hr).le
  rw [indepSets_card T hr, ← prod_sdiff sub, mul_comm]
  congr 1
  · rw [← card_range (T%r), ← prod_const, card_range]
    exact prod_congr rfl fun c hc => by
      rw [L_eq T (mem_range.mp (sub hc)), if_pos (mem_range.mp hc)]
  · have e : (range r \ range (T%r)).card = r-T%r := by rw [card_sdiff_of_subset sub]; simp
    rw [← e, ← prod_const]
    exact prod_congr rfl fun c hc => by
      obtain ⟨a,b⟩ := mem_sdiff.mp hc
      rw [L_eq T (mem_range.mp a), if_neg (mt mem_range.mpr b)]

end Leaper
