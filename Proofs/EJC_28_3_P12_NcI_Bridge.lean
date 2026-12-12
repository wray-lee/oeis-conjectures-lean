import Proofs.EJC_28_3_P12_NcI_Defs
import Proofs.EJC_28_3_P12_NcA_Bridge
import Proofs.EJC_28_3_P12_Long_M6a
import Proofs.GroupSC_Int
import Proofs.PermSC_Bridge
import Proofs.PermSC_Nerode
import Proofs.PPGen_Main
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# r32 NcI 桥：数字计数 presenter 与 `L ↔ LP` 接口

已有桥链（不新写 `L = LP`）：`L = LG (phiInd)`（`GroupSC_Int.L_eq_LG_ind`）
`= LP (transPerm phiInd)`（`PermSC_Bridge.LG_eq_LP`）。
本文件以 `σ = ZMod M`、`δ = transPerm (phiInd M c)`、`c0 = 0`、`F = {(R : ZMod M)}`
实例化，并证 `sc_gen_window_mul` 的全部前提（proof.md §2）：
`δ 0 = 1`、`MinimalPresenter`、`XP` 非空、`accP = 1`、参数系
`A1 = bPart`、`K1 = K0`、`Q1 = b / bPart`、`GenHyp`。
计数本体在 `NcI_Count`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EJC28P12

open PermSC
open PPSpec
open GroupSC
open scoped Pointwise

/-- 数字计数 presenter：`G = ZMod M` 上的平移置换
`δI b c M := transPerm (phiInd M c)`（`φ a = [a = c]`）。`b` 仅记录底。 -/
noncomputable def δI (b c M : ℕ) : ℕ → Equiv.Perm (ZMod M) :=
  transPerm (phiInd M c)

/-- `δ 0 = 1`（`0 < c`）。纸面：proof.md §2 δ(0)=id 行（L82）。难度 S。 -/
lemma δI_zero (b c M : ℕ) (hc0 : 0 < c) : δI b c M 0 = 1 := by
  apply transPerm_zero
  unfold phiInd
  rw [if_neg (by omega)]

/-- 一位作用：`δ a t = t + [a = c]`。纸面：proof.md §2 置换行（L81）。难度 S。 -/
lemma δI_apply (b c M a : ℕ) (t : ZMod M) :
    δI b c M a t = t + (if a = c then (1 : ZMod M) else 0) := by
  unfold δI transPerm phiInd
  simp only [Equiv.coe_addLeft]
  by_cases h : a = c <;> simp [h, add_comm]

/-- `run` 计数公式：`run b (δI ..) n t = t + (count_c n : ZMod M)`。
经 `run_eq_Phi` 化为 `List.prod` 作用后对数字列表归纳。
纸面：proof.md §2 `Φ(n)(t) = t + χ(n)`（L79）。难度 M。 -/
lemma run_δI (b c M : ℕ) (n : ℕ) (t : ZMod M) :
    run b (δI b c M) n t = t + ((Nat.digits b n).count c : ZMod M) := by
  have hprod : ∀ (l : List ℕ) (t : ZMod M),
      ((l.map (δI b c M)).prod) t = t + ((l.count c : ℕ) : ZMod M) := by
    intro l
    induction l with
    | nil => intro t; simp
    | cons d l ih =>
        intro t
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        rw [List.count_cons, ih t, δI_apply]
        by_cases h : d = c
        · subst h
          simp only [↓reduceIte, beq_self_eq_true, Nat.cast_add, Nat.cast_one]
          rw [add_assoc]
        · rw [if_neg h]
          have hbeq : (d == c) = false := by simp [h]
          rw [hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [run_eq_Phi]
  exact hprod (Nat.digits b n) t

/-- `XP` 成员等价 `count_c n % M = R`（`R < M`）。纸面：proof.md §2（L79–90）。
难度 S。 -/
lemma mem_XP_δI_iff (b c M R n : ℕ) (hR : R < M) :
    n ∈ XP b (δI b c M) 0 {(R : ZMod M)} ↔ (Nat.digits b n).count c % M = R := by
  haveI : NeZero M := ⟨by omega⟩
  unfold XP
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  rw [run_δI]
  simp only [zero_add]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hR]

/-- witness 数：`witI b c 0 = 0`，`witI b c (s+1) = b * witI b c s + c`，
即 proof.md §2 的 `n_R = c·(b^R−1)/(b−1)` 的递归形（L89–94）。展开恰 `s` 个数字 `c`。 -/
def witI (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => b * witI b c s + c

lemma witI_zero (b c : ℕ) : witI b c 0 = 0 := rfl

lemma witI_succ (b c s : ℕ) : witI b c (s + 1) = b * witI b c s + c := rfl

/-- witness 计数：`count_c (witI b c s) = s`（`0 < c < b`）。
纸面：proof.md §2 witness 行（L89–94）。难度 M（对 `s` 归纳 + `digits_mul_base_add`）。 -/
lemma count_witI (b c s : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b) :
    (Nat.digits b (witI b c s)).count c = s := by
  induction s with
  | zero => simp [witI_zero, Nat.digits_zero]
  | succ s ih =>
      have heq : b * witI b c s + c = witI b c s * b + c := by ring
      rw [witI_succ, heq, digits_mul_base_add b (witI b c s) c hb (by omega) hc,
        List.count_cons_self, ih]

/-- `run` 在 witness 上：`run b (δI ..) (witI b c s) t = t + (s : ZMod M)`。
纸面：proof.md §2 可达性 `δ(c)^s(0) = s`（L83）。难度 S。 -/
lemma run_witI (b c M s : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b) (t : ZMod M) :
    run b (δI b c M) (witI b c s) t = t + (s : ZMod M) := by
  rw [run_δI, count_witI b c s hb hc0 hc]

/-- `Reachable`：每个状态由某 witness 从 `0` 可达。
纸面：proof.md §2 可达行（L83）。难度 S。 -/
lemma reachable_δI (b c M : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hM : 0 < M) :
    Reachable b (δI b c M) 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  intro t
  obtain ⟨s, hs⟩ := ZMod.natCast_zmod_surjective t
  refine ⟨witI b c s, ?_⟩
  rw [run_witI b c M s hb hc0 hc, zero_add, hs]

/-- `beh` 单射：不同状态行为不同（区分词取 witness）。
纸面：proof.md §2 极小行（L84–88）。难度 M。 -/
lemma beh_δI_injective (b c M R : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hM : 0 < M) :
    Function.Injective (beh b (δI b c M) {(R : ZMod M)}) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  intro s s' hss
  obtain ⟨s0, hs0⟩ := ZMod.natCast_zmod_surjective (((R : ZMod M)) - s)
  have hkey : s + (s0 : ZMod M) = (R : ZMod M) := by rw [hs0]; abel
  have hu1 : witI b c s0 ∈ beh b (δI b c M) {(R : ZMod M)} s := by
    change run b (δI b c M) (witI b c s0) s ∈ ({(R : ZMod M)} : Set (ZMod M))
    rw [Set.mem_singleton_iff, run_witI b c M s0 hb hc0 hc]
    exact hkey
  have hu2 : witI b c s0 ∈ beh b (δI b c M) {(R : ZMod M)} s' :=
    (Set.ext_iff.mp hss (witI b c s0)).mp hu1
  have h2 : s' + (s0 : ZMod M) = (R : ZMod M) := by
    have h : run b (δI b c M) (witI b c s0) s' ∈ ({(R : ZMod M)} : Set (ZMod M)) := hu2
    rw [Set.mem_singleton_iff, run_witI b c M s0 hb hc0 hc] at h
    exact h
  have heq : s + (s0 : ZMod M) = s' + (s0 : ZMod M) := by rw [hkey, h2]
  exact add_right_cancel heq

/-- `MinimalPresenter` for δI。纸面：proof.md §2（L76–102）。难度 M（组装上两条）。 -/
lemma minimal_δI (b c M R : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hM : 2 ≤ M) :
    MinimalPresenter b (δI b c M) 0 {(R : ZMod M)} :=
  ⟨reachable_δI b c M hb hc0 hc (by omega), beh_δI_injective b c M R hb hc0 hc (by omega)⟩

/-- `XP` 非空（witness `witI b c R`）。纸面：proof.md §2（L89–94）。难度 S。 -/
lemma XP_nonempty_δI (b c M R : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hR : R < M) :
    (XP b (δI b c M) 0 {(R : ZMod M)}).Nonempty := by
  refine ⟨witI b c R, ?_⟩
  rw [mem_XP_δI_iff b c M R (witI b c R) hR, count_witI b c R hb hc0 hc]
  exact Nat.mod_eq_of_lt hR

/-- `accP = 1`：`Acc` 单点。
纸面：proof.md §2 `acc(X) = |F| = 1`（L90）。难度 M。 -/
lemma accP_δI_eq_one (b c M R : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hM : 2 ≤ M) (hR : R < M) :
    accP b (δI b c M) 0 {(R : ZMod M)} = 1 := by
  haveI : NeZero M := ⟨by omega⟩
  have hδ0 : δI b c M 0 = 1 := δI_zero b c M hc0
  have hreach := reachable_δI b c M hb hc0 hc (by omega)
  rw [accP_eq_card_Acc hb hδ0 0 {(R : ZMod M)}]
  have hAcc : Acc b (δI b c M) 0 {(R : ZMod M)} =
      {beh b (δI b c M) {(R : ZMod M)} (R : ZMod M)} := by
    ext β
    constructor
    · rintro ⟨⟨N, rfl⟩, h0⟩
      have ht : run b (δI b c M) N 0 = (R : ZMod M) := by
        have h0' : run b (δI b c M) 0 (run b (δI b c M) N 0) ∈
            ({(R : ZMod M)} : Set (ZMod M)) := by
          simpa [beh] using h0
        rwa [run_zero, Set.mem_singleton_iff] at h0'
      rw [Set.mem_singleton_iff]
      exact congrArg (beh b (δI b c M) {(R : ZMod M)}) ht
    · intro hβ
      rw [Set.mem_singleton_iff] at hβ
      subst hβ
      obtain ⟨N, hN⟩ := hreach (R : ZMod M)
      refine ⟨⟨N, ?_⟩, ?_⟩
      · exact congrArg (beh b (δI b c M) {(R : ZMod M)}) hN
      · change (0 : ℕ) ∈ beh b (δI b c M) {(R : ZMod M)} ((R : ZMod M))
        rw [beh]
        simp [run_zero]
  rw [hAcc, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- `L = LP δI` 接口。复用 `L_eq_LG_ind` + `LG_eq_LP`，不新写桥。
纸面：任务书路线桥行。难度 S。 -/
lemma L_eq_LP_δI (b c M R m r : ℕ) (hR : R < M) :
    L b c M R m r = LP b (δI b c M) 0 {(R : ZMod M)} m r := by
  have hδ : δI b c M = transPerm (phiInd M c) := rfl
  rw [hδ, ← LG_eq_LP]
  exact L_eq_LG_ind b c M R m r hR

/-- `gcd k b = bPart b k`（`B ∣ b` 时）。纸面：proof.md §2 `A1 = B`（L95–102）。
难度 M（`factorization_gcd` + `factorization_eq_of_bPartSpec`）。 -/
lemma gcd_eq_bPart (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    Nat.gcd k b = bPart b k := by
  obtain ⟨hBdvd, hBcop, hBpf⟩ := bPart_spec b k hb hk
  have hkne : k ≠ 0 := hk.ne'
  have hbne : b ≠ 0 := by omega
  have hBne : bPart b k ≠ 0 := by
    obtain ⟨m, hm⟩ := hBdvd
    intro h0
    rw [h0, zero_mul] at hm
    exact hkne hm
  have hgcdne : Nat.gcd k b ≠ 0 := (Nat.gcd_pos_of_pos_left b hk).ne'
  apply Nat.eq_of_factorization_eq' hgcdne hBne
  ext q
  rw [Nat.factorization_gcd hkne hbne]
  simp only [Finsupp.inf_apply]
  have hBfac := factorization_eq_of_bPartSpec b k (bPart b k) hb hk hkne hBdvd hBcop hBpf hBne q
  by_cases hqp : q.Prime
  · by_cases hqb : q ∣ b
    · rw [if_pos ⟨hqp, hqb⟩] at hBfac
      have hle : (bPart b k).factorization q ≤ b.factorization q :=
        (Nat.factorization_le_iff_dvd hBne hbne).mpr hB q
      rw [min_eq_left (by omega : k.factorization q ≤ b.factorization q)]
      exact hBfac.symm
    · have hb0 : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqb
      rw [if_neg (fun h => hqb h.2)] at hBfac
      omega
  · have hb0 : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_prime b hqp
    have hB0 : (bPart b k).factorization q = 0 := by
      rw [hBfac, if_neg (fun h => hqp h.1)]
    omega

/-- `A1 k b = bPart b k`。纸面：proof.md §2（L98）。难度 S。 -/
lemma A1_eq_bPart (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    A1 k b = bPart b k := gcd_eq_bPart b k hb hk hB

/-- `K1 k b = k / bPart b k`。纸面：proof.md §2 `K1 = K0`（L98）。难度 S。 -/
lemma K1_eq (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    K1 k b = k / bPart b k := by
  unfold K1
  rw [gcd_eq_bPart b k hb hk hB]

/-- `PPSpec.Q1 k b = b / bPart b k`。纸面：proof.md §2（L98）。难度 S。 -/
lemma Q1PSpec_eq (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    PPSpec.Q1 k b = b / bPart b k := by
  unfold PPSpec.Q1
  rw [gcd_eq_bPart b k hb hk hB]

/-- `GenHyp k b`（`B ∣ b` 时）。纸面：proof.md §2（L95–101）。难度 S。 -/
lemma genHyp_of_bPart_dvd (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    GenHyp k b := by
  unfold GenHyp
  rw [gcd_eq_bPart b k hb hk hB]
  exact (bPart_spec b k hb hk).2.1

end EJC28P12
