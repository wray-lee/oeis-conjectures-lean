import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.GetD
import Proofs.LU2109_Defs
import Proofs.LU55_Kernel
import Proofs.LU55_Signs
import Proofs.LU55_Blocks
import Proofs.LU55_Automaton

/-!
# LU55 主定理层（层 5）：conjecture_5_5

a55 与 conjecture_5_5 逐字照冻结稿
（冻结稿 frozen.lean，sha256
1196de2c9d9d1ed7bc0c72f5615877ca5a9ff064516848c40c9f6bec9b2f4776 已核）。

证明链（定理证明只调用前四层的接口定理）：
1. a55 在 n<64 取 a55small[n]（decide 有限段 + h_pred_ne）；
2. a55 在 n≥64 取 L_{rho(n/64)}[n mod 64]（层 2 的 a55_block_values +
   层 1 的 rho_eq/rho_pos_iff，把 proof.txt §4 的 a(n)=L_{rho(K)}[R] 桥接进；
   注意 proof.txt 中 n 与 K 的对应：n=64K+R 时 K=n/64，rho(K)=t_{K-1}t_K）；
3. 由 1、2 与层 3 的 lout_lrun_eq，a55 = seqOf lstep (.buf 0 0) lout 的
   LSB 读出序列；
4. 由层 4 的 kernel_finite（状态有限编码经 encodeState 的可达子集有限，
   见 LU55_Automaton.lrun_range_finite），2-kernel 有限。
21 元精确计数（proof.txt §5）不做：冻结陈述只要 Set.Finite，
有限改动（n=0,1,4 的哨兵差异）不影响有限性——Lean 约定下三项为 0 而非
原稿的 99，kernel 元集合会变，但有限性不变。
-/

namespace LU2109

/-- Lipka–Ulas a(n) = ⌊|h_n| / |h_{n-1}|⌋ (arXiv:2109.15243v1, Section 5).
Natural-number division of absolute values; where h_{n-1} = 0 (n = 0, 1, 4) the value is 0,
a finite modification that does not affect automaticity. -/
def a55 (n : ℕ) : ℕ := (h n).natAbs / (h (n - 1)).natAbs

lemma range32_split (s : ℕ) (hs : s < 32) :
    List.range 32 = (List.range s) ++ s :: (List.range 32).drop (s + 1) := by
  have hsplit := (List.take_append_drop (s + 1) (List.range 32)).symm
  have htake : List.take (s + 1) (List.range 32) = List.range (s + 1) := by
    rw [List.take_range, Nat.min_eq_left (by omega : s + 1 ≤ 32)]
  rw [htake] at hsplit
  have e : ∀ n : ℕ, List.range (n + 1) = List.range n ++ [n] := fun n => List.range_succ
  rw [e s] at hsplit
  have e32 : List.range 32 = List.range 31 ++ [31] := List.range_succ
  rw [e32] at hsplit ⊢
  rw [List.append_assoc] at hsplit
  exact hsplit

lemma lof_getD_even (rho : ℤ) (s : ℕ) (hs : s < 32) :
    (Lof rho).getD (2 * s) 0 = (phi1Of rho).getD s 0 := by
  have hlen1 : ((List.range s).flatMap (fun t => [(phi1Of rho).getD t 0, (phi2Of rho).getD t 0])).length = 2 * s := by
    rw [List.length_flatMap]
    simp [List.length_range, Nat.mul_comm]
  unfold Lof
  rw [range32_split s hs, List.flatMap_append, List.flatMap_cons]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen1])]
  rw [hlen1]
  simp

lemma lof_getD_odd (rho : ℤ) (s : ℕ) (hs : s < 32) :
    (Lof rho).getD (2 * s + 1) 0 = (phi2Of rho).getD s 0 := by
  have hlen1 : ((List.range s).flatMap (fun t => [(phi1Of rho).getD t 0, (phi2Of rho).getD t 0])).length = 2 * s := by
    rw [List.length_flatMap]
    simp [List.length_range, Nat.mul_comm]
  unfold Lof
  rw [range32_split s hs, List.flatMap_append, List.flatMap_cons]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen1]; omega)]
  rw [hlen1]
  simp

/-- 有界状态谓词：buf 段 b < 2^i、i < 6；kk 段 b < 64。lstep 保持此谓词。 -/
def StateB : LState → Prop
  | .buf b i => b < 2 ^ i ∧ i < 6
  | .kk b _ _ => b < 64

lemma StateB_init : StateB (.buf 0 0) := ⟨by norm_num, by norm_num⟩

lemma StateB_step {st : LState} (hst : StateB st) (bit : Bool) : StateB (lstep st bit) := by
  cases st with
  | buf b i =>
    obtain ⟨hb, hi⟩ := hst
    have hstep : lstep (.buf b i) bit =
        if i + 1 < 6 then .buf (b + (if bit then 2 ^ i else 0)) (i + 1)
        else .kk (b + (if bit then 2 ^ i else 0)) false false := rfl
    rw [hstep]
    by_cases hlt : i + 1 < 6
    · rw [if_pos hlt]
      refine ⟨?_, hlt⟩
      by_cases hbit : bit
      · rw [if_pos hbit]
        have h1 : b + 2 ^ i < 2 ^ i + 2 ^ i := Nat.add_lt_add_right hb _
        have h2 : (2 : ℕ) ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; ring
        omega
      · rw [if_neg hbit]
        have h2 : (2 : ℕ) ^ i < 2 ^ (i + 1) := by
          rw [pow_succ]
          omega
        omega
    · rw [if_neg hlt]
      have hi5 : i = 5 := by omega
      show b + (if bit then 2 ^ i else 0) < 64
      by_cases hbit : bit
      · rw [if_pos hbit]
        subst hi5
        norm_num at hb ⊢
        omega
      · rw [if_neg hbit]
        subst hi5
        norm_num at hb ⊢
        omega
  | kk b seen tz =>
    have hb : b < 64 := hst
    have hstep : lstep (.kk b seen tz) bit =
        if seen then .kk b true tz
        else if bit then .kk b true tz
        else .kk b false (!tz) := rfl
    rw [hstep]
    by_cases hseen : seen
    · rw [if_pos hseen]
      exact hb
    · rw [if_neg hseen]
      by_cases hbit : bit
      · rw [if_pos hbit]
        exact hb
      · rw [if_neg hbit]
        exact hb

lemma StateB_foldl {st : LState} (hst : StateB st) (xs : List Bool) :
    StateB (xs.foldl lstep st) := by
  induction xs generalizing st with
  | nil => exact hst
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih (StateB_step hst x)

lemma padRun_bound (e c : ℕ) : StateB (LU55Kernel.padRun lstep (.buf 0 0) e c) := by
  unfold LU55Kernel.padRun
  exact StateB_foldl StateB_init _

lemma run_bound (n : ℕ) : StateB (LU55Kernel.run lstep (.buf 0 0) n) := by
  unfold LU55Kernel.run LU55Kernel.runFrom
  exact StateB_foldl StateB_init _

/-- 带标签的有限编码（buf/kk 靠 Bool 标签区分，消除 encodeState 的碰撞）。 -/
def enc2 : LState → (Bool × Fin 64 × Fin 6 × Bool × Bool)
  | .buf b i => (true, ⟨b % 64, Nat.mod_lt _ (by norm_num)⟩, ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩, false, false)
  | .kk b seen tz => (false, ⟨b % 64, Nat.mod_lt _ (by norm_num)⟩, ⟨0, by norm_num⟩, seen, tz)

lemma enc2_inj {s t : LState} (hs : StateB s) (ht : StateB t) (h : enc2 s = enc2 t) : s = t := by
  have hbuf64 : ∀ {b i : ℕ}, b < 2 ^ i → i < 6 → b < 64 := by
    intro b i hb hi
    have hpow : (2 : ℕ) ^ i ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hpow ⊢
    omega
  cases s with
  | buf b1 i1 =>
    obtain ⟨hb1, hi1⟩ := hs
    cases t with
    | buf b2 i2 =>
      obtain ⟨hb2, hi2⟩ := ht
      simp only [enc2, Prod.mk.injEq] at h
      obtain ⟨-, h1, h2, -, -⟩ := h
      have hb : b1 = b2 := by
        have hv := congrArg Fin.val h1
        simp only [] at hv
        rwa [Nat.mod_eq_of_lt (hbuf64 hb1 hi1), Nat.mod_eq_of_lt (hbuf64 hb2 hi2)] at hv
      have hi : i1 = i2 := by
        have hv := congrArg Fin.val h2
        simp only [] at hv
        rwa [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at hv
      rw [hb, hi]
    | kk b2 se2 tz2 =>
      have hb2 : b2 < 64 := ht
      simp only [enc2, Prod.mk.injEq] at h
      obtain ⟨h0, -, -, -, -⟩ := h
      simp at h0
  | kk b1 se1 tz1 =>
    have hb1 : b1 < 64 := hs
    cases t with
    | buf b2 i2 =>
      obtain ⟨hb2, hi2⟩ := ht
      simp only [enc2, Prod.mk.injEq] at h
      obtain ⟨h0, -, -, -, -⟩ := h
      simp at h0
    | kk b2 se2 tz2 =>
      have hb2 : b2 < 64 := ht
      simp only [enc2, Prod.mk.injEq] at h
      obtain ⟨-, h1, -, h3, h4⟩ := h
      have hb : b1 = b2 := by
        have hv := congrArg Fin.val h1
        simp only [] at hv
        rwa [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hv
      rw [hb, h3, h4]

/-- a55 在 n<64 等于 a55small[n]。来源: 有限段 decide（h_0..h_63 精确表）+ 层 1 的 h_values_small；
    Python 复算 run-lsb.log 的 A64Lean 逐项一致。 -/
lemma a55_small (n : ℕ) (hn : n < 64) : a55 n = a55small.getD n 0 := by
  have h : ∀ m < 64, a55 m = a55small.getD m 0 := by decide
  exact h n hn

/-- a55 在 n≥64 的块公式（proof.txt §4）：写 n = 64K + R，
    a55 n = L_{rho(K)}[R]，rho(K) = t_{K-1} t_K。
    来源: proof.txt 第 141-145 行（§4 首段）+ 引理 6（第 147 行）。 -/
lemma a55_big (n : ℕ) (hn : 64 ≤ n) :
    a55 n = (Lof (t (n / 64 - 1) * t (n / 64))).getD (n % 64) 0 := by
  set K := n / 64 with hKdef
  set R := n % 64 with hRdef
  have hKn : n = 64 * K + R := (Nat.div_add_mod n 64).symm
  have hKpos : 1 ≤ K := Nat.div_pos hn (by norm_num)
  have hRlt : R < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨s, hslt, hRe⟩ : ∃ s, s < 32 ∧ (R = 2 * s ∨ R = 2 * s + 1) := by
    refine ⟨R / 2, by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one R with h | h
    · left; omega
    · right; omega
  have hrho : t (K - 1) * t K =
      (if decide (t (K - 1) = 1) then (1 : ℤ) else -1) * (if decide (t K = 1) then (1 : ℤ) else -1) := by
    rcases t_pm_one (K - 1) with h | h <;> rcases t_pm_one K with h2 | h2 <;>
      simp [h, h2]
  obtain ⟨h1, h2⟩ := a55_block_values K s hKpos hslt
  rcases hRe with hR | hR
  · have hn2 : n = 2 * (32 * K + s) := by omega
    have e1 : a55 n = (h (2 * (32 * K + s))).natAbs / (h (2 * (32 * K + s) - 1)).natAbs := by
      rw [hn2]; rfl
    rw [e1, h1]
    unfold phi1Val
    rw [← hrho, hR, lof_getD_even _ _ hslt]
  · have hn2 : n = 2 * (32 * K + s) + 1 := by omega
    have e2 : a55 n = (h (2 * (32 * K + s) + 1)).natAbs / (h (2 * (32 * K + s) + 1 - 1)).natAbs := by
      rw [hn2]; rfl
    have e3 : 2 * (32 * K + s) + 1 - 1 = 2 * (32 * K + s) := by omega
    rw [e2, e3, h2]
    unfold phi2Val
    rw [← hrho, hR, lof_getD_odd _ _ hslt]

/-- a55_big 的 v2 形式（与自动机输出对齐）：rho(K) = +1 ⟺ v2(K) 为奇数。
    来源: 引理 6 + rho_pos_iff（LU55_Signs）。 -/
lemma a55_big_v2 (n : ℕ) (hn : 64 ≤ n) :
    a55 n = (Lof (if Even ((n / 64).factorization 2) then (-1 : ℤ) else 1)).getD (n % 64) 0 := by
  rw [a55_big n hn]
  congr 2
  set K := n / 64 with hKdef
  have hKpos : 1 ≤ K := Nat.div_pos hn (by norm_num)
  have hiff : t (K - 1) * t K = 1 ↔ Odd (K.factorization 2) := rho_pos_iff K hKpos
  by_cases hev : Even (K.factorization 2)
  · rw [if_pos hev]
    have hnotodd : ¬ Odd (K.factorization 2) := Nat.not_odd_iff_even.mpr hev
    have hne : t (K - 1) * t K ≠ 1 := fun hh => hnotodd (hiff.mp hh)
    rcases rho_pm (K - 1) with hh | hh
    · have e : K - 1 + 1 = K := by omega
      rw [e] at hh
      exact absurd hh hne
    · have e : K - 1 + 1 = K := by omega
      rw [e] at hh
      exact hh
  · rw [if_neg hev]
    have hodd : Odd (K.factorization 2) := Nat.not_even_iff_odd.mp hev
    exact hiff.mpr hodd

/-- a55 等于 LSB 自动机的读出序列（层 3 接口的实例化）。
    来源: lout_lrun_eq（LU55_Automaton）以 f := a55 代入；
    两个假设恰为 a55_small 与 a55_big_v2。 -/
lemma a55_eq_lout_lrun : ∀ n, a55 n = lout (lrun n) :=
  lout_lrun_eq (fun n hn => a55_small n hn) (fun n hn => a55_big_v2 n hn)

lemma seqOf_eq_a55 (n : ℕ) :
    LU55Kernel.seqOf lstep (.buf 0 0) lout n = a55 n := by
  rw [a55_eq_lout_lrun n]
  rfl



/-- Conjecture 5.5: a is 2-automatic, stated as finiteness of the 2-kernel
(Allouche–Shallit, Automatic Sequences, Theorem 6.6.2). -/
theorem conjecture_5_5 :
    Set.Finite {f : ℕ → ℕ | ∃ e c : ℕ, c < 2 ^ e ∧ f = fun n => a55 (2 ^ e * n + c)} := by
  haveI : Finite {st : LState // StateB st} :=
    Finite.of_injective (fun st : {st : LState // StateB st} => enc2 st.1)
      (fun a b hab => Subtype.ext (enc2_inj a.2 b.2 hab))
  apply Set.Finite.subset
    (s := Set.range (fun p : {st : LState // StateB st} × {st : LState // StateB st} =>
      Function.update (fun n => lout (LU55Kernel.runFrom lstep p.1.1 n)) 0 (lout p.2.1)))
  · exact Set.finite_range _
  · rintro f ⟨e, c, hc, rfl⟩
    refine ⟨(⟨LU55Kernel.padRun lstep (.buf 0 0) e c, padRun_bound e c⟩,
      ⟨LU55Kernel.run lstep (.buf 0 0) c, run_bound c⟩), ?_⟩
    have h1 : (fun n => a55 (2 ^ e * n + c)) =
        fun n => LU55Kernel.seqOf lstep (.buf 0 0) lout (2 ^ e * n + c) := by
      funext n
      rw [seqOf_eq_a55]
    rw [h1, LU55Kernel.seqOf_kernel_eq_update lstep (.buf 0 0) lout hc]
    show Function.update (fun n => lout (LU55Kernel.runFrom lstep (LU55Kernel.padRun lstep (.buf 0 0) e c) n)) 0
        (LU55Kernel.seqOf lstep (.buf 0 0) lout c) =
      Function.update (fun n => lout (LU55Kernel.runFrom lstep (LU55Kernel.padRun lstep (.buf 0 0) e c) n)) 0
        (lout (LU55Kernel.run lstep (.buf 0 0) c))
    rw [seqOf_eq_a55 c]
    have hval : a55 c = lout (LU55Kernel.run lstep (.buf 0 0) c) := (seqOf_eq_a55 c).symm
    rw [hval]

end LU2109
