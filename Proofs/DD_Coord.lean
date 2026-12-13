import Proofs.DD_Occ
import Proofs.EJC_28_3_P12_Long_M2
import Proofs.EJC_28_3_P12_Main

/-!
# r40 DD：坐标 DFA（paper Lemma 2）

照 `TD_Coord` 移植（块数字 `b-1` 改一般 `d`）：`qDD` 为数值前缀左商，
`coord b d M m N = (N%m, xsOf b d M (N/m))`。`qDD_det`：同坐标同商；
`sc_eq_card_qDD`：`sc(LDD) = Nat.card (range qDD)`。本模块无 sorry。
-/

namespace DD

open EJC28P12

/-- 数值前缀左商。 -/
def qDD (b d M R m r N : ℕ) : Set (List (Fin b)) :=
  {w | (N * b ^ w.length + val b w) % m = r ∧ occDD b d ((N * b ^ w.length + val b w) / m) % M = R}

/-- 坐标：`(N mod m, xsOf (N/m))`。 -/
def coord (b d M m N : ℕ) : ℕ × ℕ × ℕ × ℕ := (N % m, xsOf b d M (N / m))

lemma mem_qDD_iff (b d M R m r N : ℕ) (w : List (Fin b)) :
    w ∈ qDD b d M R m r N ↔
      (N * b ^ w.length + val b w) % m = r ∧ occDD b d ((N * b ^ w.length + val b w) / m) % M = R :=
  Iff.rfl

lemma qDD_nil_mem (b d M R m r N : ℕ) :
    ([] : List (Fin b)) ∈ qDD b d M R m r N ↔ N % m = r ∧ occDD b d (N / m) % M = R := by
  simp [qDD, val]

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

lemma occDD_of_xs (b d M q u l : ℕ) (hb : 1 < b) (hd1 : 1 ≤ d) (hq : 0 < q) (hu : u < b ^ l)
    (hl : 0 < l) :
    occDD b d (q * b ^ l + u) % M =
      ((xsOf b d M q).2.2 + occDD b d u +
        (if (u / b ^ (l - 1)) % b = d ∧ (xsOf b d M q).2.1 = 1 then 1 else 0)) % M := by
  have h := occDD_block b d q u l hb hd1 hq hu hl
  have hx : xsOf b d M q = (1, if q % b = d then 1 else 0, occDD b d q % M) := by
    simp [xsOf, Nat.ne_of_gt hq]
  rw [h, hx]
  dsimp only []
  by_cases hbnd : (u / b ^ (l - 1)) % b = d ∧ (if q % b = d then 1 else 0) = 1
  · rw [if_pos hbnd]
    have hbd2 : (u / b ^ (l - 1)) % b = d ∧ q % b = d := by
      obtain ⟨h1, h2⟩ := hbnd
      refine ⟨h1, ?_⟩
      by_cases hqq : q % b = d
      · exact hqq
      · simp [hqq] at h2
    rw [if_pos hbd2]
    have hmodeq : occDD b d q ≡ occDD b d q % M [MOD M] := (Nat.mod_modEq _ _).symm
    have hsum := hmodeq.add_right (occDD b d u + 1)
    unfold Nat.ModEq at hsum
    have hcomm1 : occDD b d u + occDD b d q + 1 = occDD b d q + (occDD b d u + 1) := by ring
    have hcomm2 : occDD b d q % M + occDD b d u + 1 = occDD b d q % M + (occDD b d u + 1) := by ring
    rw [hcomm1, hcomm2]
    exact hsum
  · rw [if_neg hbnd]
    have hbd2 : ¬((u / b ^ (l - 1)) % b = d ∧ q % b = d) := by
      rintro ⟨h1, h2⟩
      apply hbnd
      simp [h1, h2]
    rw [if_neg hbd2]
    simp only [add_zero]
    have hmodeq : (occDD b d u + occDD b d q) ≡ (occDD b d q % M + occDD b d u) [MOD M] := by
      have e1 : occDD b d u + occDD b d q ≡ occDD b d u + occDD b d q % M [MOD M] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
      have e2 : occDD b d u + occDD b d q % M ≡ occDD b d q % M + occDD b d u [MOD M] := by
        unfold Nat.ModEq
        rw [Nat.add_comm (occDD b d u) (occDD b d q % M), Nat.add_comm (occDD b d q % M) (occDD b d u)]
      exact e1.trans e2
    exact hmodeq

lemma occDD_of_xs_zero (b d M u l : ℕ) :
    occDD b d (0 * b ^ l + u) % M = ((xsOf b d M 0).2.2 + occDD b d u +
      (if (u / b ^ (l - 1)) % b = d ∧ (xsOf b d M 0).2.1 = 1 then 1 else 0)) % M := by
  simp [xsOf, occDD_zero]

lemma accept_of_coord (b d M R m r N : ℕ) (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hm : 0 < m)
    (w : List (Fin b)) :
    w ∈ qDD b d M R m r N ↔
      ((N % m) * b ^ w.length + val b w) % m = r ∧
      ((xsOf b d M (N / m)).2.2 + occDD b d (((N % m) * b ^ w.length + val b w) / m) +
        (if (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = d ∧
          (xsOf b d M (N / m)).2.1 = 1 then 1 else 0)) % M = R := by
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
  rw [mem_qDD_iff, mod_block b m N w.length (val b w) hm,
    div_block b m N w.length (val b w) hm]
  have hcore : occDD b d ((N / m) * b ^ w.length + ((N % m) * b ^ w.length + val b w) / m) % M =
      ((xsOf b d M (N / m)).2.2 + occDD b d (((N % m) * b ^ w.length + val b w) / m) +
        (if (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = d ∧
          (xsOf b d M (N / m)).2.1 = 1 then 1 else 0)) % M := by
    by_cases hl : w.length = 0
    · rw [hl]
      simp only [pow_zero, Nat.mul_one]
      have hu0 : val b w = 0 := by
        have hlt1 : val b w < 1 := by simpa [hl] using hu
        omega
      rw [hu0]
      simp only [Nat.add_zero, Nat.zero_div, Nat.mul_zero]
      by_cases hq : N / m = 0
      · rw [hq]; simp [xsOf_zero, occDD_zero]
      · have hx : xsOf b d M (N / m) =
            (1, if (N / m) % b = d then 1 else 0, occDD b d (N / m) % M) := by
          simp [xsOf, hq]
        rw [hx]
        have h0b : ¬((0:ℕ) = d ∧ (N / m) % b = d) := by omega
        simp [occDD_zero, h0b]
    · have hlpos : 0 < w.length := Nat.pos_of_ne_zero hl
      by_cases hq : N / m = 0
      · rw [hq]
        exact occDD_of_xs_zero b d M (((N % m) * b ^ w.length + val b w) / m) w.length
      · have hqpos : 0 < N / m := Nat.pos_of_ne_zero hq
        exact occDD_of_xs b d M (N / m) (((N % m) * b ^ w.length + val b w) / m) w.length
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

/-- 同坐标 ⟹ 同商（paper Lemma 2 的数值形）。 -/
theorem qDD_det (b d M R m r N N' : ℕ) (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hm : 0 < m) (hr : r < m)
    (h : coord b d M m N = coord b d M m N') :
    qDD b d M R m r N = qDD b d M R m r N' := by
  ext w
  have e1 := accept_of_coord b d M R m r N hb hd1 hm w
  have e2 := accept_of_coord b d M R m r N' hb hd1 hm w
  have hmod : N % m = N' % m := congrArg Prod.fst h
  have hxs : xsOf b d M (N / m) = xsOf b d M (N' / m) := congrArg Prod.snd h
  rw [hmod, hxs] at e1
  exact e1.trans e2.symm

/-- 坐标一步后继。 -/
lemma coord_step (b d M m N e : ℕ) (hb : 2 ≤ b) (hd1 : 1 ≤ d) (hm : 0 < m) (he : e < b) :
    coord b d M m (N * b + e) =
      ((b * (N % m) + e) % m, feedDigit b d M (xsOf b d M (N / m)) ((b * (N % m) + e) / m)) := by
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hmod : (N * b + e) % m = (b * (N % m) + e) % m := by
    have h1 : N * b + e = (b * (N % m) + e) + m * (b * (N / m)) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  have hdiv : (N * b + e) / m = b * (N / m) + (b * (N % m) + e) / m := by
    have h1 : N * b + e = m * (b * (N / m)) + (b * (N % m) + e) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.mul_add_div hm]
  unfold coord
  rw [hmod, hdiv]
  have hcarry : (b * (N % m) + e) / m < b := by
    have hlt : N % m < m := Nat.mod_lt _ hm
    rw [Nat.div_lt_iff_lt_mul hm]
    have h1 : b * (N % m) + e < b * m := by nlinarith
    have h2 : m * b = b * m := by ring
    omega
  have hswap : b * (N / m) + (b * (N % m) + e) / m = (N / m) * b + (b * (N % m) + e) / m := by
    ring
  rw [hswap]
  have hfe := feedDigit_xsOf b d M (N / m) ((b * (N % m) + e) / m) (by omega) hd1 hcarry
  rw [hfe]

/-- `sc (LDD) = Nat.card (range qDD)`。 -/
lemma sc_eq_card_qDD (b d M R m r : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) :
    sc (LDD b d M R m r) = Nat.card (Set.range (qDD b d M R m r)) := by
  have hrange : Set.range (fun w : List (Fin b) => {v : List (Fin b) | w ++ v ∈ LDD b d M R m r}) =
      Set.range (qDD b d M R m r) := by
    ext S
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨val b w, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq]
      rw [mem_qDD_iff]
      have h1 : w ++ v ∈ LDD b d M R m r ↔
          (val b w * b ^ v.length + val b v) % m = r ∧
          occDD b d ((val b w * b ^ v.length + val b v) / m) % M = R := by
        rw [mem_LDD_iff b d M R m r hm hr, val_append]
      exact h1.symm
    · rintro ⟨N, rfl⟩
      refine ⟨wordOfNat hb N, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq]
      rw [mem_qDD_iff]
      have h1 : wordOfNat hb N ++ v ∈ LDD b d M R m r ↔
          (val b (wordOfNat hb N) * b ^ v.length + val b v) % m = r ∧
          occDD b d ((val b (wordOfNat hb N) * b ^ v.length + val b v) / m) % M = R := by
        rw [mem_LDD_iff b d M R m r hm hr, val_append]
      rwa [val_wordOfNat] at h1
  unfold sc
  rw [hrange]

end DD
