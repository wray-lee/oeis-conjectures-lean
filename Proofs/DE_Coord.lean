import Proofs.DE_Occ
import Proofs.EJC_28_3_P12_Long_M2
import Proofs.EJC_28_3_P12_Main

/-!
# Theorem DE: the coordinate DFA (Lemma 2)

The last-digit flag reads the block digit `d`, while the carry criterion reads `e`:
`qDE` is the numerical left quotient of a prefix, and `coordDE b d e M m N = (N%m, xsOfDE b d e M (N/m))`.
`qDE_det`: equal coordinates give equal quotients; `sc_eq_card_qDE`: `sc(LDE) = Nat.card (range qDE)`.
`div_block` and `mod_block` are pure arithmetic, proved here in the `DE` namespace
so that this module has no dependency on the `DD` namespace.
-/

namespace DE

open EJC28P12

/-- Numerical left quotient of a prefix. -/
def qDE (b d e M R m r N : ℕ) : Set (List (Fin b)) :=
  {w | (N * b ^ w.length + val b w) % m = r ∧ occDE b d e ((N * b ^ w.length + val b w) / m) % M = R}

/-- Coordinate: `(N mod m, xsOfDE (N/m))`. -/
def coordDE (b d e M m N : ℕ) : ℕ × ℕ × ℕ × ℕ := (N % m, xsOfDE b d e M (N / m))

lemma mem_qDE_iff (b d e M R m r N : ℕ) (w : List (Fin b)) :
    w ∈ qDE b d e M R m r N ↔
      (N * b ^ w.length + val b w) % m = r ∧ occDE b d e ((N * b ^ w.length + val b w) / m) % M = R :=
  Iff.rfl

lemma qDE_nil_mem (b d e M R m r N : ℕ) :
    ([] : List (Fin b)) ∈ qDE b d e M R m r N ↔ N % m = r ∧ occDE b d e (N / m) % M = R := by
  simp [qDE, val]

lemma div_block (b m N l e : ℕ) (hm : 0 < m) :
    (N * b ^ l + e) / m = (N / m) * b ^ l + ((N % m) * b ^ l + e) / m := by
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have h1 : N * b ^ l + e = m * ((N / m) * b ^ l) + ((N % m) * b ^ l + e) := by
    conv_lhs => rw [hdecomp]
    ring
  rw [h1, Nat.mul_add_div hm]

lemma mod_block (b m N l e : ℕ) (hm : 0 < m) :
    (N * b ^ l + e) % m = ((N % m) * b ^ l + e) % m := by
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have h1 : N * b ^ l + e = ((N % m) * b ^ l + e) + m * ((N / m) * b ^ l) := by
    conv_lhs => rw [hdecomp]
    ring
  rw [h1, Nat.add_mod, Nat.mul_mod_right]
  simp

lemma occDE_of_xs (b d e M q u l : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hq : 0 < q) (hu : u < b ^ l)
    (hl : 0 < l) :
    occDE b d e (q * b ^ l + u) % M =
      ((xsOfDE b d e M q).2.2 + occDE b d e u +
        (if (u / b ^ (l - 1)) % b = e ∧ (xsOfDE b d e M q).2.1 = 1 then 1 else 0)) % M := by
  have h := occDE_block b d e q u l hb hd1 hq hu hl
  have hx : xsOfDE b d e M q = (1, if q % b = d then 1 else 0, occDE b d e q % M) := by
    simp [xsOfDE, Nat.ne_of_gt hq]
  rw [h, hx]
  by_cases hbnd : (u / b ^ (l - 1)) % b = e ∧ (if q % b = d then 1 else 0) = 1
  · rw [if_pos hbnd]
    have hbd2 : (u / b ^ (l - 1)) % b = e ∧ q % b = d := by
      obtain ⟨h1, h2⟩ := hbnd
      refine ⟨h1, ?_⟩
      by_cases hqq : q % b = d
      · exact hqq
      · simp [hqq] at h2
    rw [if_pos hbd2]
    have hmodeq : occDE b d e q ≡ occDE b d e q % M [MOD M] := (Nat.mod_modEq _ _).symm
    have hsum := hmodeq.add_right (occDE b d e u + 1)
    unfold Nat.ModEq at hsum
    have hcomm1 : occDE b d e u + occDE b d e q + 1 = occDE b d e q + (occDE b d e u + 1) := by ring
    have hcomm2 : occDE b d e q % M + occDE b d e u + 1 = occDE b d e q % M + (occDE b d e u + 1) := by ring
    rw [hcomm1, hcomm2]
    exact hsum
  · rw [if_neg hbnd]
    have hbd2 : ¬((u / b ^ (l - 1)) % b = e ∧ q % b = d) := by
      rintro ⟨h1, h2⟩
      apply hbnd
      simp [h1, h2]
    rw [if_neg hbd2]
    simp only [add_zero]
    have hmodeq : (occDE b d e u + occDE b d e q) ≡ (occDE b d e q % M + occDE b d e u) [MOD M] := by
      have e1 : occDE b d e u + occDE b d e q ≡ occDE b d e u + occDE b d e q % M [MOD M] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
      have e2 : occDE b d e u + occDE b d e q % M ≡ occDE b d e q % M + occDE b d e u [MOD M] := by
        unfold Nat.ModEq
        rw [Nat.add_comm (occDE b d e u) (occDE b d e q % M), Nat.add_comm (occDE b d e q % M) (occDE b d e u)]
      exact e1.trans e2
    exact hmodeq

lemma occDE_of_xs_zero' (b d e M u l : ℕ) :
    occDE b d e (0 * b ^ l + u) % M = ((xsOfDE b d e M 0).2.2 + occDE b d e u +
      (if (u / b ^ (l - 1)) % b = e ∧ (xsOfDE b d e M 0).2.1 = 1 then 1 else 0)) % M := by
  simp [xsOfDE, occDE_zero]

lemma accept_of_coord (b d e M R m r N : ℕ) (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hm : 0 < m)
    (w : List (Fin b)) :
    w ∈ qDE b d e M R m r N ↔
      ((N % m) * b ^ w.length + val b w) % m = r ∧
      ((xsOfDE b d e M (N / m)).2.2 + occDE b d e (((N % m) * b ^ w.length + val b w) / m) +
        (if w.length ≠ 0 ∧ (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = e ∧
          (xsOfDE b d e M (N / m)).2.1 = 1 then 1 else 0)) % M = R := by
  have hu : val b w < b ^ w.length := val_lt_base_pow_length hb w
  have hlt : ((N % m) * b ^ w.length + val b w) / m < b ^ w.length := by
    have h1 : (N % m) * b ^ w.length + val b w < m * b ^ w.length := by
      have h2 : N % m < m := Nat.mod_lt _ hm
      have h3 : (N % m) * b ^ w.length < m * b ^ w.length :=
        (Nat.mul_lt_mul_right (show (0:ℕ) < b ^ w.length by positivity)).2 h2
      have h4 : val b w < b ^ w.length := hu
      nlinarith
    exact (Nat.div_lt_iff_lt_mul hm).2 (by
      have h4 : m * b ^ w.length = b ^ w.length * m := by ring
      rw [← h4]; exact h1)
  rw [mem_qDE_iff, mod_block b m N w.length (val b w) hm,
    div_block b m N w.length (val b w) hm]
  have hcore : occDE b d e ((N / m) * b ^ w.length + ((N % m) * b ^ w.length + val b w) / m) % M =
      ((xsOfDE b d e M (N / m)).2.2 + occDE b d e (((N % m) * b ^ w.length + val b w) / m) +
        (if w.length ≠ 0 ∧ (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = e ∧
          (xsOfDE b d e M (N / m)).2.1 = 1 then 1 else 0)) % M := by
    by_cases hl : w.length = 0
    · rw [hl]
      simp only [pow_zero, Nat.mul_one]
      have hu0 : val b w = 0 := by
        have hlt1 : val b w < 1 := by simpa [hl] using hu
        omega
      rw [hu0]
      simp only [Nat.add_zero, Nat.zero_div, Nat.mul_zero]
      by_cases hq : N / m = 0
      · rw [hq]; simp [xsOfDE_zero, occDE_zero]
      · have hx : xsOfDE b d e M (N / m) =
            (1, if (N / m) % b = d then 1 else 0, occDE b d e (N / m) % M) := by
          simp [xsOfDE, hq]
        rw [hx]
        have hlen0 : ¬(w.length ≠ 0 ∧ ((0:ℕ) / b ^ (w.length - 1)) % b = e ∧
            (if (N / m) % b = d then 1 else 0) = 1) := by
          rintro ⟨h1, -, -⟩
          exact h1 hl
        simp [occDE_zero, hlen0, hl]
    · have hlpos : 0 < w.length := Nat.pos_of_ne_zero hl
      have hcond : (if w.length ≠ 0 ∧ (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = e ∧
          (xsOfDE b d e M (N / m)).2.1 = 1 then (1:ℕ) else 0) =
          (if (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = e ∧
            (xsOfDE b d e M (N / m)).2.1 = 1 then 1 else 0) := by
        by_cases hc : (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = e ∧
            (xsOfDE b d e M (N / m)).2.1 = 1
        · rw [if_pos ⟨hl, hc.1, hc.2⟩, if_pos hc]
        · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.1, h.2.2⟩)]
      rw [hcond]
      by_cases hq : N / m = 0
      · rw [hq]
        exact occDE_of_xs_zero' b d e M (((N % m) * b ^ w.length + val b w) / m) w.length
      · have hqpos : 0 < N / m := Nat.pos_of_ne_zero hq
        exact occDE_of_xs b d e M (N / m) (((N % m) * b ^ w.length + val b w) / m) w.length
          hb hd1 hqpos hlt hlpos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← hcore]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [hcore]
    exact h2

/-- Equal coordinates give equal quotients (the numerical form of Lemma 2). -/
theorem qDE_det (b d e M R m r N N' : ℕ) (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hm : 0 < m) (hr : r < m)
    (h : coordDE b d e M m N = coordDE b d e M m N') :
    qDE b d e M R m r N = qDE b d e M R m r N' := by
  ext w
  have e1 := accept_of_coord b d e M R m r N hb hd1 hm w
  have e2 := accept_of_coord b d e M R m r N' hb hd1 hm w
  have hmod : N % m = N' % m := congrArg Prod.fst h
  have hxs : xsOfDE b d e M (N / m) = xsOfDE b d e M (N' / m) := congrArg Prod.snd h
  rw [hmod, hxs] at e1
  exact e1.trans e2.symm

/-- One-step successor of a coordinate. -/
lemma coordDE_step (b d e M m N c : ℕ) (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hm : 0 < m) (hc : c < b) :
    coordDE b d e M m (N * b + c) =
      ((b * (N % m) + c) % m, feedDigitDE b d e M (xsOfDE b d e M (N / m)) ((b * (N % m) + c) / m)) := by
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hmod : (N * b + c) % m = (b * (N % m) + c) % m := by
    have h1 : N * b + c = (b * (N % m) + c) + m * (b * (N / m)) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  have hdiv : (N * b + c) / m = b * (N / m) + (b * (N % m) + c) / m := by
    have h1 : N * b + c = m * (b * (N / m)) + (b * (N % m) + c) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.mul_add_div hm]
  unfold coordDE
  rw [hmod, hdiv]
  have hcarry : (b * (N % m) + c) / m < b := by
    have hlt : N % m < m := Nat.mod_lt _ hm
    rw [Nat.div_lt_iff_lt_mul hm]
    have h1 : b * (N % m) + c < b * m := by nlinarith
    have h2 : m * b = b * m := by ring
    omega
  have hswap : b * (N / m) + (b * (N % m) + c) / m = (N / m) * b + (b * (N % m) + c) / m := by
    ring
  rw [hswap]
  have hfe := feedDigitDE_xsOfDE b d e M (N / m) ((b * (N % m) + c) / m) (by omega) hd1 hcarry
  rw [hfe]

/-- `sc (LDE) = Nat.card (range qDE)`. -/
lemma sc_eq_card_qDE (b d e M R m r : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) :
    sc (LDE b d e M R m r) = Nat.card (Set.range (qDE b d e M R m r)) := by
  have hrange : Set.range (fun w : List (Fin b) => {v : List (Fin b) | w ++ v ∈ LDE b d e M R m r}) =
      Set.range (qDE b d e M R m r) := by
    ext S
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨val b w, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq]
      rw [mem_qDE_iff]
      have h1 : w ++ v ∈ LDE b d e M R m r ↔
          (val b w * b ^ v.length + val b v) % m = r ∧
          occDE b d e ((val b w * b ^ v.length + val b v) / m) % M = R := by
        rw [mem_LDE_iff b d e M R m r hm hr, val_append]
      exact h1.symm
    · rintro ⟨N, rfl⟩
      refine ⟨wordOfNat hb N, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq]
      rw [mem_qDE_iff]
      have h1 : wordOfNat hb N ++ v ∈ LDE b d e M R m r ↔
          (val b (wordOfNat hb N) * b ^ v.length + val b v) % m = r ∧
          occDE b d e ((val b (wordOfNat hb N) * b ^ v.length + val b v) / m) % M = R := by
        rw [mem_LDE_iff b d e M R m r hm hr, val_append]
      rwa [val_wordOfNat] at h1
  unfold sc
  rw [hrange]

end DE
