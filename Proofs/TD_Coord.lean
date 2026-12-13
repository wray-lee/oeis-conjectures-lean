import Proofs.TD_Occ
import Proofs.EJC_28_3_P12_Long_M2
import Proofs.EJC_28_3_P12_Main

/-!
# r38 TD：坐标 DFA（paper Lemma 2）

`qTD b M R m r N` 为以数值前缀 N 参数化的左商。`coord b M m N = (N%m, xsOf b M (N/m))`。
`coord_step`：坐标后继。`qTD_det`：同坐标同商（用 `occTD_block`）。
`sc_eq_card_qTD`：左商个数 = `qTD` 像的基数（仿 Long_M2 `sc_eq_card_qT` /
RS `sc_eq_card_qRS`，全模块无 sorry）。
-/

namespace TD

open EJC28P12

/-- 数值前缀左商：`{w | N*b^|w| + val w ∈ mX+r}`（用 mem 判定式写成 Prop）。 -/
def qTD (b M R m r N : ℕ) : Set (List (Fin b)) :=
  {w | (N * b ^ w.length + val b w) % m = r ∧ occTD b ((N * b ^ w.length + val b w) / m) % M = R}

/-- 坐标：`(N mod m, xsOf (N/m))`。四元组 `(ρ, started, kmp, cnt)`。 -/
def coord (b M m N : ℕ) : ℕ × ℕ × ℕ × ℕ := (N % m, xsOf b M (N / m))

/-- 左商仅由数值 N 决定前缀值（定义性预备）。 -/
lemma mem_qTD_iff (b M R m r N : ℕ) (w : List (Fin b)) :
    w ∈ qTD b M R m r N ↔
      (N * b ^ w.length + val b w) % m = r ∧ occTD b ((N * b ^ w.length + val b w) / m) % M = R := Iff.rfl

lemma qTD_nil_mem (b M R m r N : ℕ) :
    ([] : List (Fin b)) ∈ qTD b M R m r N ↔ N % m = r ∧ occTD b (N / m) % M = R := by
  simp [qTD, val]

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

lemma occTD_of_xs (b M q u l : ℕ) (hb : 1 < b) (hq : 0 < q) (hu : u < b ^ l) (hl : 0 < l) :
    occTD b (q * b ^ l + u) % M =
      ((xsOf b M q).2.2 + occTD b u +
        (if (u / b ^ (l - 1)) % b = b - 1 ∧ (xsOf b M q).2.1 = 1 then 1 else 0)) % M := by
  have h := occTD_block b q u l hb hq hu hl
  have hx : xsOf b M q = (1, if q % b = b - 1 then 1 else 0, occTD b q % M) := by
    simp [xsOf, Nat.ne_of_gt hq]
  rw [h, hx]
  dsimp only []
  by_cases hbnd : (u / b ^ (l - 1)) % b = b - 1 ∧ (if q % b = b - 1 then 1 else 0) = 1
  · rw [if_pos hbnd]
    have hbd2 : (u / b ^ (l - 1)) % b = b - 1 ∧ q % b = b - 1 := by
      obtain ⟨h1, h2⟩ := hbnd
      refine ⟨h1, ?_⟩
      by_cases hqq : q % b = b - 1
      · exact hqq
      · simp [hqq] at h2
    rw [if_pos hbd2]
    have hmodeq : occTD b q ≡ occTD b q % M [MOD M] := (Nat.mod_modEq _ _).symm
    have hsum := hmodeq.add_right (occTD b u + 1)
    unfold Nat.ModEq at hsum
    have hcomm1 : occTD b u + occTD b q + 1 = occTD b q + (occTD b u + 1) := by ring
    have hcomm2 : occTD b q % M + occTD b u + 1 = occTD b q % M + (occTD b u + 1) := by ring
    rw [hcomm1, hcomm2]
    exact hsum
  · rw [if_neg hbnd]
    have hbd2 : ¬((u / b ^ (l - 1)) % b = b - 1 ∧ q % b = b - 1) := by
      rintro ⟨h1, h2⟩
      apply hbnd
      simp [h1, h2]
    rw [if_neg hbd2]
    simp only [add_zero]
    have hmodeq : (occTD b u + occTD b q) ≡ (occTD b q % M + occTD b u) [MOD M] := by
      have e1 : occTD b u + occTD b q ≡ occTD b u + occTD b q % M [MOD M] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
      have e2 : occTD b u + occTD b q % M ≡ occTD b q % M + occTD b u [MOD M] := by
        unfold Nat.ModEq
        rw [Nat.add_comm (occTD b u) (occTD b q % M), Nat.add_comm (occTD b q % M) (occTD b u)]
      exact e1.trans e2
    exact hmodeq

lemma occTD_of_xs_zero (b M u l : ℕ) :
    occTD b (0 * b ^ l + u) % M = ((xsOf b M 0).2.2 + occTD b u +
      (if (u / b ^ (l - 1)) % b = b - 1 ∧ (xsOf b M 0).2.1 = 1 then 1 else 0)) % M := by
  simp [xsOf, occTD_zero]

lemma accept_of_coord (b M R m r N : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (w : List (Fin b)) :
    w ∈ qTD b M R m r N ↔
      ((N % m) * b ^ w.length + val b w) % m = r ∧
      ((xsOf b M (N / m)).2.2 + occTD b (((N % m) * b ^ w.length + val b w) / m) +
        (if (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = b - 1 ∧
          (xsOf b M (N / m)).2.1 = 1 then 1 else 0)) % M = R := by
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
  rw [mem_qTD_iff, mod_block b m N w.length (val b w) hm,
    div_block b m N w.length (val b w) hm]
  have hcore : occTD b ((N / m) * b ^ w.length + ((N % m) * b ^ w.length + val b w) / m) % M =
      ((xsOf b M (N / m)).2.2 + occTD b (((N % m) * b ^ w.length + val b w) / m) +
        (if (((N % m) * b ^ w.length + val b w) / m / b ^ (w.length - 1)) % b = b - 1 ∧
          (xsOf b M (N / m)).2.1 = 1 then 1 else 0)) % M := by
    by_cases hl : w.length = 0
    · rw [hl]
      simp only [pow_zero, Nat.mul_one]
      have hu0 : val b w = 0 := by
        have hlt1 : val b w < 1 := by simpa [hl] using hu
        omega
      rw [hu0]
      simp only [Nat.add_zero, Nat.zero_div, Nat.mul_zero]
      by_cases hq : N / m = 0
      · rw [hq]; simp [xsOf_zero, occTD_zero]
      · have hx : xsOf b M (N / m) =
            (1, if (N / m) % b = b - 1 then 1 else 0, occTD b (N / m) % M) := by
          simp [xsOf, hq]
        rw [hx]
        have h0b : ¬((0:ℕ) = b - 1 ∧ (N / m) % b = b - 1) := by omega
        simp [occTD_zero, h0b]
    · have hlpos : 0 < w.length := Nat.pos_of_ne_zero hl
      by_cases hq : N / m = 0
      · rw [hq]
        exact occTD_of_xs_zero b M (((N % m) * b ^ w.length + val b w) / m) w.length
      · have hqpos : 0 < N / m := Nat.pos_of_ne_zero hq
        exact occTD_of_xs b M (N / m) (((N % m) * b ^ w.length + val b w) / m) w.length
          (by omega) hqpos hlt hlpos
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
theorem qTD_det (b M R m r N N' : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (h : coord b M m N = coord b M m N') :
    qTD b M R m r N = qTD b M R m r N' := by
  ext w
  have e1 := accept_of_coord b M R m r N hb hm w
  have e2 := accept_of_coord b M R m r N' hb hm w
  have hmod : N % m = N' % m := congrArg Prod.fst h
  have hxs : xsOf b M (N / m) = xsOf b M (N' / m) := congrArg Prod.snd h
  rw [hmod, hxs] at e1
  exact e1.trans e2.symm

/-- 坐标一步后继：读数 d 后 `N ↦ N*b+d`，坐标 `(bρ+d)%m` 配 carry 喂入。
carry 界 `κ < b` 用 `β<m`、`d<b`。 -/
lemma coord_step (b M m N d : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hd : d < b) :
    coord b M m (N * b + d) =
      ((b * (N % m) + d) % m, feedDigit b M (xsOf b M (N / m)) ((b * (N % m) + d) / m)) := by
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hmod : (N * b + d) % m = (b * (N % m) + d) % m := by
    have h1 : N * b + d = (b * (N % m) + d) + m * (b * (N / m)) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  have hdiv : (N * b + d) / m = b * (N / m) + (b * (N % m) + d) / m := by
    have h1 : N * b + d = m * (b * (N / m)) + (b * (N % m) + d) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.mul_add_div hm]
  unfold coord
  rw [hmod, hdiv]
  have hcarry : (b * (N % m) + d) / m < b := by
    have hlt : N % m < m := Nat.mod_lt _ hm
    rw [Nat.div_lt_iff_lt_mul hm]
    have h1 : b * (N % m) + d < b * m := by nlinarith
    have h2 : m * b = b * m := by ring
    omega
  have hswap : b * (N / m) + (b * (N % m) + d) / m = (N / m) * b + (b * (N % m) + d) / m := by
    ring
  rw [hswap]
  have hfe := feedDigit_xsOf b M (N / m) ((b * (N % m) + d) / m) (by omega) hcarry
  rw [hfe]

/-- `sc (LTD) = Nat.card (range qTD)`（仿 Long_M2 `sc_eq_card_qT`）。 -/
lemma sc_eq_card_qTD (b M R m r : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m) :
    sc (LTD b M R m r) = Nat.card (Set.range (qTD b M R m r)) := by
  have hrange : Set.range (fun w : List (Fin b) => {v : List (Fin b) | w ++ v ∈ LTD b M R m r}) =
      Set.range (qTD b M R m r) := by
    ext S
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨val b w, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq]
      rw [mem_qTD_iff]
      have h1 : w ++ v ∈ LTD b M R m r ↔
          (val b w * b ^ v.length + val b v) % m = r ∧
          occTD b ((val b w * b ^ v.length + val b v) / m) % M = R := by
        rw [mem_LTD_iff b M R m r hm hr, val_append]
      exact h1.symm
    · rintro ⟨N, rfl⟩
      refine ⟨wordOfNat hb N, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq]
      rw [mem_qTD_iff]
      have h1 : wordOfNat hb N ++ v ∈ LTD b M R m r ↔
          (val b (wordOfNat hb N) * b ^ v.length + val b v) % m = r ∧
          occTD b ((val b (wordOfNat hb N) * b ^ v.length + val b v) / m) % M = R := by
        rw [mem_LTD_iff b M R m r hm hr, val_append]
      rwa [val_wordOfNat] at h1
  unfold sc
  rw [hrange]

end TD
