import Proofs.FibClosedC_Words
import Proofs.MBonacciClosedC_Closed
import Proofs.MBonacciClosedC_U
import Proofs.MBonacciClosedC_Words
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Fib.Basic

/-!
# Basic period lemmas for the Fibonacci word (m = 2)

This module formalises the basic lemmas at the start of the paper
(main-proof.md section 2, blueprint section 2): Lemma 2.1 primitivity
of r n by letter counts, Lemma 2.2 smallest period F_{n+1} of r n
using Fine-Wilf (List.HasPeriod.gcd), Lemma 2.3 overlapping
occurrences give a period, and Lemma 2.4 x m ++ y m has x m as suffix.
The minimality statement adds 0 < p, since HasPeriod w 0 always holds.
-/

namespace MBonacciCC

theorem count_reverse_eq (a : Nat) : forall l : List Nat, l.reverse.count a = l.count a
  | [] => rfl
  | b :: t => by
    have ih : t.reverse.count a = t.count a := count_reverse_eq a t
    rw [List.reverse_cons, List.count_append, ih]
    rw [List.count_cons]
    by_cases hb : b = a <;> simp [hb]

theorem h2_count_one : forall n, (h 2 n).count 1 = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [h_recur2 n, List.count_append, h2_count_one (n + 1), h2_count_one n]
    have hfib : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rw [hfib, Nat.add_comm]

theorem h2_count_zero : forall n, (h 2 n).count 0 = Nat.fib (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [h_recur2 n, List.count_append, h2_count_zero (n + 1), h2_count_zero n]
    have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      have h := Nat.fib_add_two (n := n + 1)
      simpa using h
    have e1 : n + 1 + 1 = n + 2 := by omega
    have e2 : n + 2 + 1 = n + 3 := by omega
    rw [e1, e2, hfib, Nat.add_comm]

theorem r_count_one (n : Nat) : (r n).count 1 = Nat.fib n := by
  unfold r
  rw [count_reverse_eq, h2_count_one n]

theorem r_count_zero (n : Nat) : (r n).count 0 = Nat.fib (n + 1) := by
  unfold r
  rw [count_reverse_eq, h2_count_zero n]


/-- Helper: power word via repeated append avoids HPow on List. -/
def rep (u : List Nat) : Nat -> List Nat
  | 0 => []
  | e+1 => u ++ rep u e

theorem rep_zero (u : List Nat) : rep u 0 = [] := rfl
theorem rep_succ (u : List Nat) (e : Nat) : rep u (e+1) = u ++ rep u e := rfl

theorem rep_length (u : List Nat) : forall e, (rep u e).length = e * u.length
  | 0 => by simp [rep]
  | e+1 => by simp [rep, List.length_append, rep_length u e]; ring

theorem rep_count (u : List Nat) (a : Nat) : forall e, (rep u e).count a = e * u.count a
  | 0 => by simp [rep]
  | e+1 => by simp [rep, List.count_append, rep_count u a e]; ring

/-- Lemma 2.1: r n is primitive. Stated with rep instead of HPow. -/
theorem period_prim_2_1 (n : Nat) : forall u e, r n = rep u e -> e = 1 := by
  intro u e he
  rcases Nat.eq_zero_or_pos e with rfl | hepos
  · exfalso
    rw [rep_zero] at he
    have hlen : (r n).length = 0 := by rw [he]; rfl
    rw [r_length] at hlen
    have hpos : 0 < Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    omega
  · have hd0 : e ∣ Nat.fib (n + 1) := by
      have h1 : (r n).count 0 = e * u.count 0 := by rw [he, rep_count]
      rw [r_count_zero n] at h1
      exact Dvd.intro (u.count 0) h1.symm
    have hd1 : e ∣ Nat.fib n := by
      have h1 : (r n).count 1 = e * u.count 1 := by rw [he, rep_count]
      rw [r_count_one n] at h1
      exact Dvd.intro (u.count 1) h1.symm
    have hcop : Nat.gcd (Nat.fib (n + 1)) (Nat.fib n) = 1 := by
      have h := Nat.fib_coprime_fib_succ n
      rw [Nat.Coprime] at h
      rw [Nat.gcd_comm]; exact h
    have hdvd : e ∣ Nat.gcd (Nat.fib (n + 1)) (Nat.fib n) := Nat.dvd_gcd hd0 hd1
    rw [hcop] at hdvd
    exact Nat.dvd_one.mp hdvd

/-- suffix_2_4 helper: drop lemmas with explicit lengths. Defer full proof to Lean check file. -/
theorem getElem?_of_prefix {a b : List Nat} (h : a <+: b) {i : Nat} (hi : i < a.length) :
    a[i]? = b[i]? := by
  obtain ⟨t, rfl⟩ := h
  exact (List.getElem?_append_left hi).symm

theorem hasPeriod_reverse {w : List Nat} {p : Nat} (h : List.HasPeriod w p) :
    List.HasPeriod w.reverse p := by
  rw [List.hasPeriod_iff_getElem?] at h ⊢
  intro i hi
  rw [List.length_reverse] at hi
  have hip : i + p < w.length := by omega
  have hj : w.length - (i + p) - 1 < w.length - p := by omega
  have he := h (w.length - (i + p) - 1) hj
  have he' : w[w.length - 1 - (i + p)]? = w[w.length - 1 - i]? := by
    have h1 : w.length - 1 - (i + p) = w.length - (i + p) - 1 := by omega
    have h2 : w.length - 1 - i = w.length - (i + p) - 1 + p := by omega
    rw [h1, h2]
    exact he
  rw [List.getElem?_reverse (by omega : i < w.length)]
  rw [List.getElem?_reverse hip]
  exact he'.symm

theorem h_period_step (n : Nat) : List.HasPeriod (h 2 (n+2)) (h 2 (n+1)).length := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  have hrec : h 2 (n+2) = h 2 (n+1) ++ h 2 n := h_recur2 n
  have hpre : h 2 n <+: h 2 (n+1) := h_prefix_le (m := 2) (by omega) (by omega)
  have hlenle : (h 2 n).length <= (h 2 (n+1)).length := hpre.length_le
  rw [hrec, List.length_append] at hi
  have hi2 : i < (h 2 n).length := by omega
  rw [hrec, List.getElem?_append_left (by omega : i < (h 2 (n+1)).length),
    List.getElem?_append_right (by omega : (h 2 (n+1)).length <= i + (h 2 (n+1)).length)]
  rw [show i + (h 2 (n+1)).length - (h 2 (n+1)).length = i by omega]
  exact (getElem?_of_prefix hpre hi2).symm

theorem hp_drop {w : List Nat} {p : Nat} (h : List.HasPeriod w p) :
    List.HasPeriod (w.drop p) p := by
  rw [List.hasPeriod_iff_getElem?] at h ⊢
  intro i hi
  have h' := h (i+p) (by simp at hi; omega)
  simp only [List.getElem?_drop] at *
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

theorem take_drop_eq_of_period {w : List Nat} {p : Nat} (h : List.HasPeriod w p)
    (hp : 2*p <= w.length) : (w.drop p).take p = w.take p := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < p
  · simp only [List.getElem?_take_of_lt hi, List.getElem?_drop]
    have hlen : p + (w.length - p) = w.length := Nat.add_sub_of_le (by omega)
    have hsub : p <= w.length - p := by omega
    have hi' : i < w.length - p := lt_of_lt_of_le hi hsub
    have hp' := (List.hasPeriod_iff_getElem?.mp h) i hi'
    simpa [Nat.add_comm] using hp'.symm
  · simp [show p <= i by omega]

theorem period_rep {d e : Nat} {w : List Nat} (hd : 0 < d) (hlen : w.length = e*d)
    (h : List.HasPeriod w d) : w = rep (w.take d) e := by
  induction e generalizing w with
  | zero =>
    have hlen0 : w.length = 0 := by simpa using hlen
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen0
    simp [hw, rep]
  | succ e ih =>
    cases e with
    | zero =>
      have hlen1 : w.length = d := by simpa using hlen
      calc
        w = w.take d ++ w.drop d := (List.take_append_drop d w).symm
        _ = rep (w.take d) 1 := by
          rw [rep_succ]
          simp [List.drop_eq_nil_of_le (show w.length <= d by omega), rep]
    | succ e =>
      have htail_len : (w.drop d).length = (e+1)*d := by
        simp only [List.length_drop, hlen]
        have heq : (e+1+1)*d = d + (e+1)*d := by ring
        rw [heq, Nat.add_sub_cancel_left]
      have htail : w.drop d = rep ((w.drop d).take d) (e+1) :=
        ih htail_len (hp_drop h)
      have hpre : (w.drop d).take d = w.take d := take_drop_eq_of_period h (by
        rw [hlen]
        have heq : (e+1+1)*d = d + (e+1)*d := by ring
        rw [heq]
        have hdle : d <= (e+1)*d := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left d (show 1 <= e+1 by omega)
        omega)
      rw [hpre] at htail
      calc
        w = w.take d ++ w.drop d := (List.take_append_drop d w).symm
        _ = rep (w.take d) (e+1+1) := by rw [rep_succ, htail]

theorem r_period_step (n : Nat) : List.HasPeriod (r (n+2)) (Nat.fib (n+3)) := by
  have hlen : (h 2 (n+1)).length = Nat.fib (n+3) := h2_length _
  rw [← hlen]
  exact hasPeriod_reverse (h_period_step n)

theorem hasPeriod_of_prefix {u w : List Nat} {p : Nat} (h : List.HasPeriod w p)
    (hu : u <+: w) : List.HasPeriod u p := by
  obtain ⟨t, rfl⟩ := hu
  exact List.HasPeriod.factor (u := []) (v := u) (w := t) h

theorem suffix_drop_eq {x w : List Nat} (hx : x <:+ w) : w.drop (w.length - x.length) = x := by
  obtain ⟨s, rfl⟩ := hx
  simp

theorem r_suffix_next (n : Nat) : r n <:+ r (n+1) := by
  cases n with
  | zero => exact ⟨[1], by decide⟩
  | succ n => exact ⟨r n, r_recur n⟩

theorem hasPeriod_of_drop_prefix {x : List Nat} {p : Nat} (h : x.drop p <+: x) :
    List.HasPeriod x p := by
  rw [List.HasPeriod]
  rw [← List.prefix_append_right_inj (x.take p)] at h
  simpa [List.take_append_drop] using h

theorem border_hasPeriod {u x w : List Nat} (huP : u <+: w) (hxP : x <+: w)
    (huS : u <:+ w) (hxS : x <:+ w) (hle : u.length <= x.length) :
    List.HasPeriod x (x.length - u.length) := by
  have hu' := suffix_drop_eq huS
  have hx' := suffix_drop_eq hxS
  have hxlen : x.length <= w.length := hxP.length_le
  have hdrop : x.drop (x.length - u.length) = u := by
    calc
      x.drop (x.length - u.length) = (w.drop (w.length - x.length)).drop (x.length - u.length) := by rw [hx']
      _ = w.drop ((w.length - x.length) + (x.length - u.length)) := List.drop_drop
      _ = w.drop (w.length - u.length) := by congr 1; omega
      _ = u := hu'
  have hpre : u <+: x := by
    rw [List.prefix_iff_eq_take] at huP hxP ⊢
    have huw : u.length <= w.length := huS.length_le
    rw [huP, hxP, List.take_take, List.length_take_of_le huw, min_eq_left hle]
  apply hasPeriod_of_drop_prefix
  rw [hdrop]
  exact hpre

theorem count_perm {u v : List Nat} (h : u.Perm v) (a : Nat) : u.count a = v.count a := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.count_cons, ih]
  | swap _ _ _ => simp only [List.count_cons]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem period_prim_of_perm (n : Nat) {w : List Nat} (hw : w.Perm (r n)) :
    forall u e, w = rep u e -> e = 1 := by
  intro u e he
  rcases Nat.eq_zero_or_pos e with rfl | hepos
  · exfalso
    rw [rep_zero] at he
    have hlen : w.length = 0 := by rw [he]; rfl
    have hrlen : (r n).length = Nat.fib (n+2) := r_length n
    have hperm := hw.length_eq
    have hpos : 0 < Nat.fib (n+2) := Nat.fib_pos.mpr (by omega)
    omega
  · have hd0 : e ∣ Nat.fib (n+1) := by
      have h1 : w.count 0 = e * u.count 0 := by rw [he, rep_count]
      rw [count_perm hw 0, r_count_zero n] at h1
      exact Dvd.intro (u.count 0) h1.symm
    have hd1 : e ∣ Nat.fib n := by
      have h1 : w.count 1 = e * u.count 1 := by rw [he, rep_count]
      rw [count_perm hw 1, r_count_one n] at h1
      exact Dvd.intro (u.count 1) h1.symm
    have hcop : Nat.gcd (Nat.fib (n+1)) (Nat.fib n) = 1 := by
      have h := Nat.fib_coprime_fib_succ n
      rw [Nat.Coprime] at h
      rw [Nat.gcd_comm]; exact h
    have hdvd : e ∣ Nat.gcd (Nat.fib (n+1)) (Nat.fib n) := Nat.dvd_gcd hd0 hd1
    rw [hcop] at hdvd
    exact Nat.dvd_one.mp hdvd

theorem r_take_period_perm_succ (n : Nat) (hn : 1 <= n) :
    ((r (n+2)).take (Nat.fib (n+3))).Perm (r (n+1)) := by
  have hw : r (n+2) = r n ++ r (n+1) := (r_recur n).symm
  have hs : r (n+1) = r (n-1) ++ r n := by
    have h : r (n-1) ++ r (n-1+1) = r (n-1+2) := r_recur (n-1)
    have e1 : n-1+1 = n := Nat.sub_add_cancel hn
    have e2 : n-1+2 = n+1 := by omega
    rw [e1, e2] at h
    exact h.symm
  have h1 : (r n).length = Nat.fib (n+2) := r_length n
  have h2 : (r (n-1)).length = Nat.fib (n+1) := by
    have h := r_length (n-1)
    have e : n-1+2 = n+1 := by omega
    rw [e] at h
    exact h
  have hq : Nat.fib (n+3) = (r n).length + (r (n-1)).length := by
    rw [h1, h2]
    have hf := Nat.fib_add_two (n := n+1)
    have e : n+1+1 = n+2 := by omega
    rw [e] at hf
    simpa [Nat.add_comm] using hf
  rw [hw, hs, List.take_append, hq]
  have htake : (r (n-1) ++ r n).take (r (n-1)).length = r (n-1) := List.take_left
  rw [List.take_of_length_le (by omega : (r n).length <= (r n).length + (r (n-1)).length)]
  rw [show (r n).length + (r (n-1)).length - (r n).length = (r (n-1)).length by omega, htake]
  exact List.perm_append_comm

theorem r_take_period_perm (n : Nat) (hn : 2 <= n) :
    ((r n).take (Nat.fib (n+1))).Perm (r (n-1)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        have hn0 : 1 <= n+1 := Nat.le_add_left 1 n
        have h := r_take_period_perm_succ (n+1) hn0
        simpa [Nat.add_assoc] using h

theorem r_hasPeriod (n : Nat) (hn : 2 <= n) : List.HasPeriod (r n) (Nat.fib (n+1)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      simpa [Nat.add_assoc] using r_period_step n

theorem drop_double {z a : List Nat} :
    ((z ++ (a ++ z)) ++ (a ++ z)).drop (a ++ z).length = z ++ (a ++ z) := by
  rw [List.append_assoc, List.drop_append]
  simp [List.length_append]

theorem r_suffix_two (n : Nat) : r (n-2) <:+ r n := by
  cases n with
  | zero => exact List.suffix_refl _
  | succ n =>
    cases n with
    | zero => exact r_suffix_next 0
    | succ n =>
      simpa [Nat.add_assoc] using (r_suffix_next n).trans (r_suffix_next (n+1))

/-- Prefix and suffix transfer for reversed h-words. -/
theorem r_prefix_two (n : Nat) (hn : 2 <= n) : r (n-2) <+: r n := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        have h := r_recur 0
        exact ⟨r 1, h⟩
      | succ n =>
        have h := r_recur (n+1)
        refine ⟨r (n+2), ?_⟩
        have he : n + 3 - 2 = n + 1 := by omega
        rw [he]
        simpa only [Nat.add_assoc, Nat.reduceAdd] using h

theorem primitive_rep_exponent (n : Nat) {w : List Nat} {d e : Nat}
    (hw : w.Perm (r n)) (hd : 0 < d) (hlen : w.length = e*d)
    (hper : List.HasPeriod w d) : e = 1 := by
  have he : w = rep (w.take d) e := period_rep hd hlen hper
  exact period_prim_of_perm n hw _ _ he

theorem no_small_period (n : Nat) (hn : 4 <= n) {p : Nat} (hp : 0 < p)
    (hple : p <= Nat.fib n) (hper : List.HasPeriod (r n) p) : False := by
  let q := Nat.fib (n+1)
  let d := Nat.gcd p q
  have hqpos : 0 < q := by change 0 < Nat.fib (n+1); exact Nat.fib_pos.mpr (by omega)
  have hqper : List.HasPeriod (r n) q := r_hasPeriod n (by omega)
  have hdpos : 0 < d := by change 0 < Nat.gcd p q; exact Nat.gcd_pos_of_pos_right p hqpos
  have hdlt : d < q := by
    have hdle : d <= p := Nat.gcd_le_left q hp
    have hpq : p < q := by
      change p < Nat.fib (n+1)
      exact lt_of_le_of_lt hple (Nat.fib_lt_fib_succ (by omega))
    omega
  have hlen : (r n).length = Nat.fib (n+2) := r_length n
  have hfw : p + q - d <= (r n).length := by
    have hdle : d <= p := Nat.gcd_le_left q hp
    have hfib : Nat.fib (n+2) = Nat.fib n + q := by
      have h := Nat.fib_add_two (n := n)
      simpa [q, Nat.add_comm] using h
    rw [hlen, hfib]
    omega
  have hdper : List.HasPeriod (r n) d := hper.gcd hqper hfw
  have htakeper : List.HasPeriod ((r n).take q) d :=
    hasPeriod_of_prefix hdper (List.take_prefix q _)
  have hqle : q <= (r n).length := by rw [hlen]; change Nat.fib (n+1) <= Nat.fib (n+2); exact Nat.fib_mono (by omega)
  have htakelen : ((r n).take q).length = q := List.length_take_of_le hqle
  have hdvd : d ∣ q := Nat.gcd_dvd_right p q
  have hlenrep : ((r n).take q).length = (q/d)*d := by
    rw [htakelen, Nat.div_mul_cancel hdvd]
  have hperm : ((r n).take q).Perm (r (n-1)) := by
    have h := r_take_period_perm n (by omega)
    simpa [q] using h
  have he := primitive_rep_exponent (n-1) hperm hdpos hlenrep htakeper
  have hqd : q = d := by
    have hlen' := htakelen
    rw [hlenrep, he, Nat.one_mul] at hlen'
    exact hlen'.symm
  omega

theorem period_take_drop_eq {w : List Nat} {p : Nat} (h : List.HasPeriod w p) :
    (w.drop p).take (w.length-p) = w.take (w.length-p) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length-p
  · simp only [List.getElem?_take_of_lt hi, List.getElem?_drop]
    simpa [Nat.add_comm] using ((List.hasPeriod_iff_getElem?.mp h) i hi).symm
  · simp [List.getElem?_eq_none, show w.length-p <= i by omega]

theorem no_large_period (n : Nat) (hn : 4 <= n)
    (ih : ∀ m, m < n -> 2 <= m -> ∀ p, 0 < p -> List.HasPeriod (r m) p ->
      Nat.fib (m+1) <= p)
    {p : Nat} (hpl : Nat.fib n < p) (hplt : p < Nat.fib (n+1))
    (hper : List.HasPeriod (r n) p) : False := by
  let b := (r n).drop p
  let u := r (n-2)
  let k := b.length - u.length
  have hsucc : u <:+ r n := r_suffix_two n
  have hbsucc : b <:+ r n := List.drop_suffix p _
  have hulen : u.length = Nat.fib n := by
    have h := r_length (n-2)
    have he : n-2+2 = n := by omega
    rw [he] at h
    exact h
  have hblen : b.length = (r n).length - p := List.length_drop
  have hwlen : (r n).length = Nat.fib (n+2) := r_length _
  have hfib : Nat.fib (n+2) = Nat.fib (n+1) + Nat.fib n := by
    have h := Nat.fib_add_two (n := n)
    simpa [Nat.add_comm] using h
  have hle : u.length < b.length := by rw [hulen, hblen, hwlen, hfib]; omega
  have hbpre : b <+: r n := by
    dsimp [b]
    rw [List.prefix_iff_eq_take]
    rw [List.length_drop]
    have h := period_take_drop_eq hper
    have hlen : ((r n).drop p).length = (r n).length-p := by simp
    have h' : (r n).drop p = (r n).take ((r n).length-p) := by
      calc
        (r n).drop p = ((r n).drop p).take ((r n).length-p) := by
          rw [← hlen, List.take_of_length_le (Nat.le_refl _)]
        _ = (r n).take ((r n).length-p) := h
    exact h'
  have hbper : List.HasPeriod b k :=
    border_hasPeriod (r_prefix_two n (by omega)) hbpre hsucc hbsucc (Nat.le_of_lt hle)
  have hrec : Nat.fib (n+1) = Nat.fib (n-1) + Nat.fib n := by
    have h := Nat.fib_add_two (n := n-1)
    have e1 : n-1+1 = n := by omega
    have e2 : n-1+2 = n+1 := by omega
    rw [e1, e2] at h
    exact h
  have hk : k = Nat.fib (n+1) - p := by
    dsimp [k]
    rw [hblen, hulen, hwlen, hfib, Nat.sub_sub]
    omega
  have hkshort : k < Nat.fib (n-1) := by
    rw [hk]
    have hlt : p < Nat.fib (n-1) + Nat.fib n := by
      rw [← hrec]
      exact hplt
    have hpos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
    omega
  have hupre : u <+: b := by
    rw [List.prefix_iff_eq_take] at hbpre ⊢
    rw [hbpre, List.take_take, min_eq_left (Nat.le_of_lt hle)]
    exact List.prefix_iff_eq_take.mp (r_prefix_two n (by omega))
  have huper : List.HasPeriod u k := hasPeriod_of_prefix hbper hupre
  have hkpos : 0 < k := by dsimp [k]; omega
  have hih := ih (n-2) (by omega) (by omega) k hkpos huper
  have he : n-2+1 = n-1 := by omega
  rw [he] at hih
  omega

theorem period_lower (n : Nat) (hn : 2 <= n) :
    ∀ p, 0 < p -> List.HasPeriod (r n) p -> Nat.fib (n+1) <= p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hper
    by_contra hnot
    have hplt : p < Nat.fib (n+1) := by omega
    by_cases hn4 : 4 <= n
    · by_cases hsmall : p <= Nat.fib n
      · exact no_small_period n hn4 hp hsmall hper
      · exact no_large_period n hn4
          (fun m hmn hm q hq hqm => ih m hmn hm q hq hqm)
          (by omega) hplt hper
    · have hn2 : n = 2 ∨ n = 3 := by omega
      rcases hn2 with rfl | rfl
      · have hf2 : Nat.fib (2+1) = 2 := by decide
        have hp1 : p = 1 := by omega
        subst p
        have hlen : (r 2).length = 3 := by decide
        have hbad : (r 2)[0]? ≠ (r 2)[1]? := by decide
        exact hbad ((List.hasPeriod_iff_getElem?.mp hper) 0 (by omega))
      · have hf3 : Nat.fib (3+1) = 3 := by decide
        have hp12 : p = 1 ∨ p = 2 := by omega
        rcases hp12 with rfl | rfl
        · have hlen : (r 3).length = 5 := by decide
          have hzero := (List.hasPeriod_iff_getElem?.mp hper) 0 (by omega)
          have hbad : (r 3)[0]? ≠ (r 3)[1]? := by decide
          exact hbad hzero
        · have hlen : (r 3).length = 5 := by decide
          have hzero := (List.hasPeriod_iff_getElem?.mp hper) 0 (by omega)
          have hbad : (r 3)[0]? ≠ (r 3)[2]? := by decide
          exact hbad hzero

theorem period_min_2_2 (n : Nat) (hn : 2 <= n) :
    List.HasPeriod (r n) (Nat.fib (n+1)) ∧
      ∀ p, 0 < p -> p < Nat.fib (n+1) -> ¬ List.HasPeriod (r n) p := by
  refine ⟨r_hasPeriod n hn, ?_⟩
  intro p hp hplt hper
  exact (not_le_of_gt hplt) (period_lower n hn p hp hper)

theorem suffix_2_4 (m : Nat) (hm : 1 <= m) : (x m ++ y m).drop (Ylen m) = x m := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => decide
    | succ m =>
      have hx : x (m+2) = r (2*(m+2) - 2) ++ y (m+2) := by
        have h : r (2*(m+2) - 2) ++ r (2*(m+2) - 2 + 1) = r (2*(m+2) - 2 + 2) := r_recur _
        have he1 : 2*(m+2) - 2 + 1 = 2*(m+2) - 1 := by omega
        have he2 : 2*(m+2) - 2 + 2 = 2*(m+2) := by omega
        rw [he1, he2] at h
        exact h.symm
      have hy : (y (m+2)).length = Ylen (m+2) := y_length _ (by omega)
      have hydecomp : y (m+2) = r (2*(m+2) - 3) ++ r (2*(m+2) - 2) := by
        have h : r (2*(m+2) - 3) ++ r (2*(m+2) - 3 + 1) = r (2*(m+2) - 3 + 2) := r_recur _
        have he1 : 2*(m+2) - 3 + 1 = 2*(m+2) - 2 := by omega
        have he2 : 2*(m+2) - 3 + 2 = 2*(m+2) - 1 := by omega
        rw [he1, he2] at h
        exact h.symm
      rw [hx, ← hy]
      simpa only [hydecomp] using
        (drop_double (z := r (2*(m+2) - 2)) (a := r (2*(m+2) - 3)))

theorem period_overlap_list {x w : List Nat} {j j' : Nat} (hjj : j < j')
    (ho : Occ x w j) (ho' : Occ x w j') (hgap : j' - j < x.length) :
    List.HasPeriod x (j' - j) := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  obtain ⟨s, r, hs, hw⟩ := ho
  obtain ⟨s', r', hs', hw'⟩ := ho'
  have h1 : w[j + i]? = x[i]? := by simpa [hs] using occ_getElem? hw (j := i) (by omega)
  have h2 : w[j' + i]? = x[i]? := by simpa [hs'] using occ_getElem? hw' (j := i) (by omega)
  have h3 : j + (i + (j' - j)) = j' + i := by omega
  have h1gap : w[j + (i + (j' - j))]? = x[i + (j' - j)]? := by
    simpa [hs] using occ_getElem? hw (j := i + (j' - j)) (by omega)
  rw [← h1gap, h3, h2]

/-- Paper Lemma 2.3 in the paper's finite-factor notation. -/
theorem period_overlap_2_3 {m j j' L : Nat}
    (he : fac m j L = fac m j' L) (hjj : j < j') (hgap : j' - j < L) :
    List.HasPeriod (fac m j L) (j' - j) := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  have hlen : (fac m j L).length = L := by simp [fac]
  rw [hlen] at hi
  have hiL : i + (j' - j) < L := by omega
  have hi' : i < L := by omega
  have he' := congrArg (fun z : List Nat => z[i]?) he
  simp only [fac, List.getElem?_map, List.getElem?_range, hi', Option.map_some,
    Option.some.injEq] at he'
  simp only [fac, List.getElem?_map, List.getElem?_range, hi', hiL, Option.map_some,
    Option.some.injEq]
  rw [he']
  congr 1
  omega

end MBonacciCC
