import Proofs.RS_Occ
import Proofs.EJC_28_3_P12_Long_M2

/-!
# r36 RS：坐标 DFA（paper Lemma 2）

`qRS M R m r N` 为以数值前缀 N 参数化的左商。`coord M m N = (N%m, xsOf M (N/m))`。
`coord_step`：坐标后继。`qRS_det`：同坐标同商（用 `RS_Occ.occ11_block` 的
MSD 形态对后缀长度归纳证明，或由一步后继归纳）。`sc_eq_card_qRS`：
左商个数 = `qRS` 像的基数（仿 Long_M2 的 `qT_range_eq_fam` + `wordOfNat`）。
本模块无 sorry。
-/

namespace RS

open EJC28P12

/-- 数值前缀左商：`{w | N*2^|w| + val w ∈ mX+r}`（用 mem 判定式写成 Prop）。 -/
def qRS (M R m r N : ℕ) : Set (List (Fin 2)) :=
  {w | (N * 2 ^ w.length + val 2 w) % m = r ∧ occ11 ((N * 2 ^ w.length + val 2 w) / m) % M = R}

/-- 坐标：`(N mod m, xsOf (N/m))`。 -/
def coord (M m N : ℕ) : ℕ × ℕ × ℕ × ℕ := (N % m, xsOf M (N / m))

/-- 左商仅由数值 N 决定前缀值（定义性预备）。 -/
lemma mem_qRS_iff (M R m r N : ℕ) (w : List (Fin 2)) :
    w ∈ qRS M R m r N ↔
      (N * 2 ^ w.length + val 2 w) % m = r ∧ occ11 ((N * 2 ^ w.length + val 2 w) / m) % M = R := Iff.rfl

lemma qRS_nil_mem (M R m r N : ℕ) :
    ([] : List (Fin 2)) ∈ qRS M R m r N ↔ N % m = r ∧ occ11 (N / m) % M = R := by
  simp [qRS, val]

lemma div_block (m N l e : ℕ) (hm : 0 < m) :
    (N * 2 ^ l + e) / m = (N / m) * 2 ^ l + ((N % m) * 2 ^ l + e) / m := by
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have h1 : N * 2 ^ l + e = m * ((N / m) * 2 ^ l) + ((N % m) * 2 ^ l + e) := by
    conv_lhs => rw [hdecomp]
    ring
  rw [h1, Nat.mul_add_div hm]

lemma mod_block (m N l e : ℕ) (hm : 0 < m) :
    (N * 2 ^ l + e) % m = ((N % m) * 2 ^ l + e) % m := by
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have h1 : N * 2 ^ l + e = ((N % m) * 2 ^ l + e) + m * ((N / m) * 2 ^ l) := by
    conv_lhs => rw [hdecomp]
    ring
  rw [h1, Nat.add_mod, Nat.mul_mod_right]
  simp

lemma occ11_of_xs (M q u l : ℕ) (hq : 0 < q) (hu : u < 2 ^ l) (hl : 0 < l) :
    occ11 (q * 2 ^ l + u) % M =
      ((xsOf M q).2.2 + occ11 u + (if (xsOf M q).2.1 = 1 ∧ Nat.testBit u (l - 1) = true then 1 else 0)) % M := by
  have h := occ11_block q u l hq hu hl
  have hx : xsOf M q = (1, q % 2, occ11 q % M) := by simp [xsOf, Nat.ne_of_gt hq]
  rw [h, hx]
  dsimp only []
  by_cases hb : q % 2 = 1 ∧ Nat.testBit u (l - 1) = true
  · rw [if_pos hb]
    have hmodeq : occ11 q ≡ occ11 q % M [MOD M] := (Nat.mod_modEq _ _).symm
    exact hmodeq.add_right (occ11 u + 1)
  · rw [if_neg hb]
    simp [Nat.add_mod]

lemma occ11_of_xs_zero (M u l : ℕ) :
    occ11 (0 * 2 ^ l + u) % M = ((xsOf M 0).2.2 + occ11 u +
      (if (xsOf M 0).2.1 = 1 ∧ Nat.testBit u (l - 1) = true then 1 else 0)) % M := by
  simp [xsOf, occ11_zero]

lemma accept_of_coord (M R m r N : ℕ) (hm : 0 < m) (w : List (Fin 2)) :
    w ∈ qRS M R m r N ↔
      ((N % m) * 2 ^ w.length + val 2 w) % m = r ∧
      ((xsOf M (N / m)).2.2 + occ11 (((N % m) * 2 ^ w.length + val 2 w) / m) +
        (if (xsOf M (N / m)).2.1 = 1 ∧ Nat.testBit (((N % m) * 2 ^ w.length + val 2 w) / m) (w.length - 1) = true then 1 else 0)) % M = R := by
  have hu : val 2 w < 2 ^ w.length := val_lt_base_pow_length (by norm_num) w
  have hlt : ((N % m) * 2 ^ w.length + val 2 w) / m < 2 ^ w.length := by
    have h1 : (N % m) * 2 ^ w.length + val 2 w < m * 2 ^ w.length := by
      have h2 : N % m < m := Nat.mod_lt _ hm
      have h3 : (N % m) * 2 ^ w.length < m * 2 ^ w.length :=
        (Nat.mul_lt_mul_right (show (0:ℕ) < 2 ^ w.length by positivity)).2 h2
      have h4 : val 2 w < 2 ^ w.length := hu
      have h5 : (N % m + 1) * 2 ^ w.length ≤ m * 2 ^ w.length := by
        apply Nat.mul_le_mul_right
        omega
      nlinarith
    exact (Nat.div_lt_iff_lt_mul hm).2 (by
      have h4 : m * 2 ^ w.length = 2 ^ w.length * m := by ring
      rw [← h4]; exact h1)
  rw [mem_qRS_iff, mod_block m N w.length (val 2 w) hm, div_block m N w.length (val 2 w) hm]
  have hcore : occ11 ((N / m) * 2 ^ w.length + ((N % m) * 2 ^ w.length + val 2 w) / m) % M =
      ((xsOf M (N / m)).2.2 + occ11 (((N % m) * 2 ^ w.length + val 2 w) / m) +
        (if (xsOf M (N / m)).2.1 = 1 ∧ Nat.testBit (((N % m) * 2 ^ w.length + val 2 w) / m) (w.length - 1) = true then 1 else 0)) % M := by
    by_cases hl : w.length = 0
    · rw [hl]
      simp only [pow_zero, Nat.mul_one]
      have hu0 : val 2 w = 0 := by
        have hlt1 : val 2 w < 1 := by simpa [hl] using hu
        omega
      rw [hu0]
      simp only [Nat.add_zero, Nat.zero_div, Nat.mul_zero]
      by_cases hq : N / m = 0
      · rw [hq]; simp [xsOf_zero, occ11_zero]
      · have hx : xsOf M (N / m) = (1, (N / m) % 2, occ11 (N / m) % M) := by simp [xsOf, hq]
        rw [hx]
        simp [occ11_zero]
    · have hlpos : 0 < w.length := Nat.pos_of_ne_zero hl
      by_cases hq : N / m = 0
      · rw [hq]
        have h3 := occ11_of_xs_zero M (((N % m) * 2 ^ w.length + val 2 w) / m) w.length
        rw [h3]
      · have hqpos : 0 < N / m := Nat.pos_of_ne_zero hq
        exact occ11_of_xs M (N / m) (((N % m) * 2 ^ w.length + val 2 w) / m) w.length hqpos hlt hlpos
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
theorem qRS_det (M R m r N N' : ℕ) (hm : 0 < m) (hr : r < m)
    (h : coord M m N = coord M m N') :
    qRS M R m r N = qRS M R m r N' := by
  ext w
  have e1 := accept_of_coord M R m r N hm w
  have e2 := accept_of_coord M R m r N' hm w
  have hmod : N % m = N' % m := congrArg Prod.fst h
  have hxs : xsOf M (N / m) = xsOf M (N' / m) := congrArg Prod.snd h
  rw [hmod, hxs] at e1
  exact e1.trans e2.symm

/-- 坐标一步后继：读数 d 后 `N ↦ 2N+d`，坐标 `(2ρ+d)%m` 配 carry 喂入。 -/
lemma coord_step (M m N d : ℕ) (hm : 0 < m) (hd : d < 2) :
    coord M m (N * 2 + d) =
      ((2 * (N % m) + d) % m, feedDigit M (xsOf M (N / m)) ((2 * (N % m) + d) / m)) := by
  have hdecomp : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hmod : (N * 2 + d) % m = (2 * (N % m) + d) % m := by
    have h1 : N * 2 + d = (2 * (N % m) + d) + m * (2 * (N / m)) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  have hdiv : (N * 2 + d) / m = 2 * (N / m) + (2 * (N % m) + d) / m := by
    have h1 : N * 2 + d = m * (2 * (N / m)) + (2 * (N % m) + d) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [h1, Nat.mul_add_div hm]
  unfold coord
  rw [hmod, hdiv]
  have hcarry : (2 * (N % m) + d) / m < 2 := by
    have hlt : N % m < m := Nat.mod_lt _ hm
    rw [Nat.div_lt_iff_lt_mul hm]
    have h1 : 2 * (N % m) + d < 2 * m := by omega
    have h2 : m * 2 = 2 * m := by ring
    omega
  have hswap : 2 * (N / m) + (2 * (N % m) + d) / m = (N / m) * 2 + (2 * (N % m) + d) / m := by ring
  rw [hswap, feedDigit_xsOf _ _ _ hcarry]

/-- `sc (LRS) = Nat.card (range qRS)`（仿 Long_M2 `sc_eq_card_qT`）。 -/
lemma sc_eq_card_qRS (M R m r : ℕ) (hm : 0 < m) (hr : r < m) :
    sc (LRS M R m r) = Nat.card (Set.range (qRS M R m r)) := by
  have hrange : Set.range (fun w : List (Fin 2) => {v : List (Fin 2) | w ++ v ∈ LRS M R m r}) =
      Set.range (qRS M R m r) := by
    ext S
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨val 2 w, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq]
      rw [mem_qRS_iff]
      have h1 : w ++ v ∈ LRS M R m r ↔
          (val 2 w * 2 ^ v.length + val 2 v) % m = r ∧
          occ11 ((val 2 w * 2 ^ v.length + val 2 v) / m) % M = R := by
        rw [mem_LRS_iff M R m r hm hr, val_append]
      exact h1.symm
    · rintro ⟨N, rfl⟩
      refine ⟨wordOfNat (by norm_num : 2 ≤ 2) N, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq]
      rw [mem_qRS_iff]
      have h1 : wordOfNat (by norm_num : 2 ≤ 2) N ++ v ∈ LRS M R m r ↔
          (val 2 (wordOfNat (by norm_num : 2 ≤ 2) N) * 2 ^ v.length + val 2 v) % m = r ∧
          occ11 ((val 2 (wordOfNat (by norm_num : 2 ≤ 2) N) * 2 ^ v.length + val 2 v) / m) % M = R := by
        rw [mem_LRS_iff M R m r hm hr, val_append]
      rwa [val_wordOfNat] at h1
  unfold sc
  rw [hrange]

end RS
