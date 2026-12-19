import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Proofs.LU55_Blocks
import Proofs.LU55_Signs

/-!
# LU55 自动机层（层 3）：LSB 位级自动机与 a55 的等式

对应 proof.txt §4。原稿读 MSB（最高位到最低位，192 状态）；本蓝图改读 LSB
（最低位优先），理由：层 4 的通用引理需要 LSB 方向（decimation
`a(2^e n + c)` 先读低 e 位，与 kernel 定义直接对齐），且 LSB 状态与原稿
不变量一一对应（已在 Python 独立复算：run-lsb.log，n < 2^16 零失配）。

LSB 状态机：
- 前 6 步（buf 段）：记录已读低位拼出的 buf = n mod 2^{已读位数} 与位数 i；
  输出 A64[buf] 的约定只在最终位数 < 6（即 n < 64）时使用。
- 第 6 步起（k 段）：buf 冻结为 n mod 64；seen 记录"K 的二进制展开是否
  已出现第一个 1"（等价于 n ≥ 64 的高位部分非零）；tz 记录第一个 1
  之前零的个数奇偶 = v2(K) mod 2。
  - 读到 bit=1 且 seen=false：seen 变 true，tz 不变（v2 计数停止）。
  - 读到 bit=0 且 seen=false：tz 翻转（多一个尾零）。
  - seen=true 后 bit 不再影响 tz。
- 输出：buf 段输出 `a55small[buf]`（Lean 约定 a55 在 n<64 的值，含
  a55(0)=a55(1)=a55(4)=0）；k 段输出 `Lof rho)[buf]`，rho = +1 当 tz 为真
  （v2(K) 奇）否则 -1 —— 由引理 6 rho_pos_iff。

注意 n=0 的边缘：digits 2 0 = []，run 停在初态 buf 段，输出 a55small[0]=0，
与 Lean 约定的 a55 0 = 0 一致（(h 0).natAbs / (h (0-1)).natAbs = 0 / 0 = 0）。
此即任务要求的 "handle n = 0, 1, 4 with the Lean convention of a55"。
-/

namespace LU2109

/-- Lean 约定下 a55 在 n < 64 的值表（a55(0)=a55(1)=a55(4)=0，其余等于哨兵表
    在该 n 的回退值）。来源: Python 独立复算 run-lsb.log（A64Lean）；
    与原稿 A64（哨兵 99）的区别仅在 {0,1,4} 三项。 -/
def a55small : List ℕ :=
  [0,0,1,0,0,1,2,0,3,0,2,0,0,2,1,0,2,1,1,0,1,1,1,0,3,0,2,0,0,2,1,0,
   4,0,2,0,0,2,1,0,4,0,2,0,0,2,1,0,2,1,1,0,1,1,1,0,3,0,2,0,0,2,1,0]

/-- LSB 自动机状态。 -/
inductive LState : Type
  | buf (b : ℕ) (i : ℕ)            -- 已读 i (<6) 个低位，b = 低 i 位拼出的数
  | kk (b : ℕ) (seen : Bool) (tz : Bool)  -- b = n mod 64 冻结；seen/tz 见文件头
  deriving DecidableEq

/-- LSB 一步转移（读一位）。 -/
def lstep : LState → Bool → LState
  | .buf b i, bit => if i + 1 < 6 then .buf (b + (if bit then 2 ^ i else 0)) (i + 1)
                     else .kk (b + (if bit then 2 ^ i else 0)) false false
  | .kk b seen tz, bit =>
      if seen then .kk b true tz
      else if bit then .kk b true tz
      else .kk b false (!tz)

/-- LSB 自动机输出。 -/
def lout : LState → ℕ
  | .buf b _ => a55small.getD b 0
  | .kk b _seen tz => (Lof (if tz then (1 : ℤ) else -1)).getD b 0

/-- n 的 LSB 位序列（Bool 形式）与自动机 run。 -/
def lbits (n : ℕ) : List Bool := (Nat.digits 2 n).map (fun d => d != 0)

def lrun (n : ℕ) : LState := (lbits n).foldl lstep (.buf 0 0)

/-- a55 的冻结定义副本在此？不——a55 本体只在 LU55_Main 定义一次（逐字冻结稿）。
    本层只证：任何满足 a55 公式与块值公式的函数都等于 lout ∘ lrun；
    Main 模块负责把两者接上。 -/
private lemma lbits_cons {n : ℕ} (hn : 0 < n) :
    lbits n = (n % 2 != 0) :: lbits (n / 2) := by
  rw [lbits, lbits, Nat.digits_def' (by norm_num) hn]
  rfl

private lemma kk_fold_shape (b : ℕ) (seen tz : Bool) (xs : List Bool) :
    ∃ s t, List.foldl lstep (.kk b seen tz) xs = .kk b s t := by
  induction xs generalizing seen tz with
  | nil => exact ⟨seen, tz, rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases x with
    | true =>
      have hstep : lstep (.kk b seen tz) true = .kk b true tz := by
        cases seen <;> simp [lstep]
      rw [hstep]
      exact ih true tz
    | false =>
      cases seen with
      | true =>
        have hstep : lstep (.kk b true tz) false = .kk b true tz := by simp [lstep]
        rw [hstep]
        exact ih true tz
      | false =>
        have hstep : lstep (.kk b false tz) false = .kk b false (!tz) := by simp [lstep]
        rw [hstep]
        exact ih false (!tz)

private lemma kk_fold_seen_true (b : ℕ) (tz : Bool) (xs : List Bool) :
    List.foldl lstep (.kk b true tz) xs = .kk b true tz := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hstep : lstep (.kk b true tz) x = .kk b true tz := by
      cases x <;> simp [lstep]
    rw [hstep]
    exact ih

private lemma kk_fold_last_true (b : ℕ) (tz : Bool) (xs : List Bool)
    (hx : xs ≠ []) (hlast : xs.getLast hx = true) :
    ∃ t, List.foldl lstep (.kk b false tz) xs = .kk b true t := by
  induction xs generalizing tz with
  | nil => exact absurd rfl hx
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hx_eq0 : x = true := by
        have h := hlast
        rwa [List.getLast_singleton'] at h
      rw [List.foldl_cons, List.foldl_nil]
      subst hx_eq0
      have hstep : lstep (.kk b false tz) true = .kk b true tz := by simp [lstep]
      rw [hstep]
      exact ⟨tz, rfl⟩
    | cons y ys =>
      rw [List.foldl_cons]
      cases x with
      | true =>
        have hstep : lstep (.kk b false tz) true = .kk b true tz := by simp [lstep]
        rw [hstep, kk_fold_seen_true]
        exact ⟨tz, rfl⟩
      | false =>
        have hstep : lstep (.kk b false tz) false = .kk b false (!tz) := by simp [lstep]
        rw [hstep]
        have hlast' : (y :: ys).getLast (by simp) = true := by
          have h := hlast
          rwa [List.getLast_cons (by simp)] at h
        obtain ⟨t, ht⟩ := ih (tz := !tz) (by simp) hlast'
        exact ⟨t, ht⟩

private lemma lbits_length_le {n : ℕ} (hn : n < 64) : (lbits n).length ≤ 6 := by
  have h := (Nat.digits_length_le_iff (b := 2) (k := 6) (by norm_num) n).mpr
  have hn' : n < 2 ^ 6 := hn
  have h2 := h hn'
  simpa [lbits] using h2

private lemma lbits_length_ge {n : ℕ} (hn : 64 ≤ n) : 6 ≤ (lbits n).length := by
  have hcon : (2 : ℕ) ^ 6 ≤ n := by
    have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    omega
  have h2 := (Nat.lt_digits_length_iff (b := 2) (k := 6) (by norm_num) n).mpr hcon
  have hle : 6 ≤ (Nat.digits 2 n).length := Nat.le_of_lt h2
  simpa [lbits] using hle

private lemma getLast_map (f : ℕ → Bool) (l : List ℕ) :
    (l.map f).getLast? = l.getLast?.map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil =>
      show (List.map f [hd]).getLast? = Option.map f [hd].getLast?
      rfl
    | cons hd2 tl2 =>
      have h1 : (hd :: hd2 :: tl2).getLast? = (hd2 :: tl2).getLast? := by
        rw [List.getLast?_cons_cons]
      have h2 : ((hd :: hd2 :: tl2).map f).getLast? = ((hd2 :: tl2).map f).getLast? := by
        simp only [List.map_cons]
        rw [List.getLast?_cons_cons]
      rw [h2, ih, h1]

private lemma lbits_ne_nil {n : ℕ} (hn : n ≠ 0) : lbits n ≠ [] := by
  have hdig : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  intro hnil
  apply hdig
  cases hd : Nat.digits 2 n with
  | nil => rfl
  | cons d ds =>
    unfold lbits at hnil
    rw [hd] at hnil
    simp at hnil

private lemma lbits_last_true {n : ℕ} (hn : n ≠ 0) :
    (lbits n).getLast (lbits_ne_nil hn) = true := by
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast := Nat.getLast_digit_ne_zero 2 hn
  have hne2 : lbits n ≠ [] := lbits_ne_nil hn
  have key : (lbits n).getLast? = some true := by
    have e1 : (lbits n).getLast? = (Nat.digits 2 n).getLast?.map (fun d => d != 0) :=
      getLast_map _ _
    have e2 : (Nat.digits 2 n).getLast? = some ((Nat.digits 2 n).getLast hne) :=
      List.getLast?_eq_getLast_of_ne_nil hne
    rw [e1, e2]
    simp [hlast]
  rw [List.getLast?_eq_getLast_of_ne_nil hne2] at key
  exact Option.some.inj key

/-- lbits 取 i 位 = map 下的 digits 取 i 位。 -/
private lemma lbits_take_map (n i : ℕ) :
    (lbits n).take i = ((Nat.digits 2 n).take i).map (fun d => d != 0) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    cases n with
    | zero => simp [lbits]
    | succ m =>
      have hn0 : (0 : ℕ) < m + 1 := Nat.succ_pos m
      rw [lbits_cons hn0, Nat.digits_def' (by norm_num) hn0]
      simp only [List.take_succ_cons, List.map_cons]
      congr 1
      exact ih ((m + 1) / 2)

-- ofDigits 富余零：末尾补零不变值
private lemma ofDigits_append_zeros {l : List ℕ} {k : ℕ} :
    Nat.ofDigits 2 (l ++ List.replicate k 0) = Nat.ofDigits 2 l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ]
    have happend : l ++ 0 :: List.replicate k 0 = (l ++ [0]) ++ List.replicate k 0 := by
      simp [List.append_assoc]
    rw [happend, Nat.ofDigits_append]
    simp [ih]

/-- ofDigits 取模：前 i 位之值 = n mod 2^i（i ≤ 位数时；尾随零自然处理）。
    归纳于 i：digits n = (n%2) :: digits (n/2)，ofDigits 前段 + 2^i * ofDigits 后段。 -/
private lemma ofDigits_take_mod {n i : ℕ} (hni : i ≤ (Nat.digits 2 n).length) :
    Nat.ofDigits 2 ((Nat.digits 2 n).take i) = n % 2 ^ i := by
  induction i generalizing n with
  | zero =>
    simp only [List.take_zero, pow_zero, Nat.mod_one, Nat.ofDigits_nil]
  | succ i ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have hdig : Nat.digits 2 n = (n % 2) :: Nat.digits 2 (n / 2) :=
        Nat.digits_def' (by norm_num) hn0
      have hlen : i ≤ (Nat.digits 2 (n / 2)).length := by
        rw [hdig] at hni
        simp only [List.length_cons] at hni
        omega
      have htail : Nat.ofDigits 2 ((Nat.digits 2 n).take (i + 1)) =
          (n % 2) + 2 * Nat.ofDigits 2 ((Nat.digits 2 (n / 2)).take i) := by
        rw [hdig, List.take_succ_cons]
        simp only [Nat.ofDigits_cons]
      rw [htail, ih hlen]
      have hdecomp : n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
      have hpow : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      have hlt1 : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hlt2 : (n / 2) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
      have hlt : n % 2 + 2 * ((n / 2) % 2 ^ i) < 2 * 2 ^ i := by
        have hpos : 0 < 2 ^ i := by positivity
        have hmul : 2 * ((n / 2) % 2 ^ i) ≤ 2 * (2 ^ i - 1) := by
          have hle : (n / 2) % 2 ^ i ≤ 2 ^ i - 1 := by omega
          exact Nat.mul_le_mul_left 2 hle
        omega
      have hmod : (n % 2 + 2 * ((n / 2) % 2 ^ i)) % (2 * 2 ^ i) =
          n % 2 + 2 * ((n / 2) % 2 ^ i) := Nat.mod_eq_of_lt hlt
      -- 目标： (n%2) + 2*((n/2)%2^i) = n % 2^(i+1)；右端经 hpow 与 hdecomp 化简
      rw [hpow]
      conv_rhs => rw [hdecomp]
      -- RHS: (n%2 + 2*(n/2)) % (2*2^i)
      -- (n/2) % 2^i 出现：先把 2*(n/2) 的模拆为 2*((n/2)%2^i)（mod_mul_left 形）
      have hsplit : (n % 2 + 2 * (n / 2)) % (2 * 2 ^ i) =
          (n % 2 + 2 * ((n / 2) % 2 ^ i)) % (2 * 2 ^ i) := by
        have h1 : (2 * (n / 2)) % (2 * 2 ^ i) = 2 * ((n / 2) % 2 ^ i) := by
          rw [Nat.mul_mod_mul_left]
        have h2 : ∀ a b c : ℕ, (a + b) % c = (a % c + b % c) % c :=
          fun a b c => Nat.add_mod a b c
        calc (n % 2 + 2 * (n / 2)) % (2 * 2 ^ i)
            = ((n % 2) % (2 * 2 ^ i) + (2 * (n / 2)) % (2 * 2 ^ i)) % (2 * 2 ^ i) := h2 _ _ _
          _ = (n % 2 + 2 * ((n / 2) % 2 ^ i)) % (2 * 2 ^ i) := by
              have hltc : n % 2 < 2 * 2 ^ i := by
                have hpos : 0 < 2 ^ i := by positivity
                omega
              rw [Nat.mod_eq_of_lt hltc, h1]
      rw [hsplit, hmod]

/-- buf 段一步：从 buf b i 读一位 bit（i < 6 时留在 buf 段；i = 5 时转 kk）。 -/
private lemma lstep_buf (b i : ℕ) (bit : Bool) :
    lstep (.buf b i) bit =
      if i + 1 < 6 then .buf (b + (if bit then 2 ^ i else 0)) (i + 1)
      else .kk (b + (if bit then 2 ^ i else 0)) false false := rfl

/-- lbits 第 i 位（i < length）= digits 第 i 位的 Bool 映射。 -/
private lemma lbits_getElem {n i : ℕ} (hi : i < (lbits n).length) :
    (lbits n)[i] = (((Nat.digits 2 n)[i]'(by
      have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
      omega)) != 0) := by
  have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
  simp only [lbits]
  exact List.getElem_map _

/-- ofDigits 前 i+1 位 = ofDigits 前 i 位 + 第 i 位 * 2^i。 -/
private lemma ofDigits_take_succ {n i : ℕ} (hi : i < (Nat.digits 2 n).length) :
    Nat.ofDigits 2 ((Nat.digits 2 n).take (i + 1)) =
      Nat.ofDigits 2 ((Nat.digits 2 n).take i) +
        (Nat.digits 2 n)[i] * 2 ^ i := by
  have hsplit : (Nat.digits 2 n).take (i + 1) =
      (Nat.digits 2 n).take i ++ [(Nat.digits 2 n)[i]'hi] := by
    have h := List.take_succ_drop (l := Nat.digits 2 n) (n := i) (stop := 0) hi
    simpa using h
  rw [hsplit, Nat.ofDigits_append]
  have hlen : ((Nat.digits 2 n).take i).length = i :=
    List.length_take_of_le hi.le
  simp [hlen, Nat.ofDigits_singleton]
  ring

/-- buf 段 foldl：对 take i 的 lbits 归纳，累加值 = ofDigits 前段。
    归纳步用 take_succ_drop 把 take (i+1) 拆为 take i ++ 第 i 位。 -/
private lemma buf_fold_take {n i : ℕ} (hi : i ≤ 6)
    (hni : i ≤ (lbits n).length) :
    List.foldl lstep (.buf 0 0) ((lbits n).take i) =
      if i < 6 then .buf (Nat.ofDigits 2 ((Nat.digits 2 n).take i)) i
      else .kk (Nat.ofDigits 2 ((Nat.digits 2 n).take 6)) false false := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have hsplit : (lbits n).take (i + 1) =
        (lbits n).take i ++ [(lbits n)[i]'(by omega)] := by
      have h := List.take_succ_drop (l := lbits n) (n := i) (stop := 0) (by omega)
      simpa using h
    rw [hsplit, List.foldl_append]
    have hih := ih (n := n) (hi := by omega) (by omega)
    rw [List.foldl_cons, List.foldl_nil, hih]
    have hbit : (lbits n)[i]'(by omega) =
        (((Nat.digits 2 n)[i]'(by
          have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
          omega)) != 0) := lbits_getElem (by omega)
    have hstep_bit : (if (lbits n)[i]'(by omega) then (2 : ℕ) ^ i else 0) =
        (Nat.digits 2 n)[i]'(by
          have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
          omega) * 2 ^ i := by
      rw [hbit]
      have hdlt : (Nat.digits 2 n)[i]'(by
        have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
        omega) < 2 := by
        have hmem : (Nat.digits 2 n)[i]'(by
          have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
          omega) ∈ Nat.digits 2 n := List.getElem_mem _
        exact Nat.digits_lt_base (by norm_num) hmem
      by_cases hd0 : (Nat.digits 2 n)[i]'(by
        have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
        omega) = 0
      · simp [hd0]
      · have hd1 : (Nat.digits 2 n)[i]'(by
            have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
            omega) = 1 := by omega
        simp [hd1]
    by_cases hlt6 : i + 1 < 6
    · have hilt6 : i < 6 := by omega
      rw [if_pos hilt6]
      rw [lstep_buf, if_pos hlt6]
      rw [if_pos hlt6]
      have hof : Nat.ofDigits 2 ((Nat.digits 2 n).take (i + 1)) =
          Nat.ofDigits 2 ((Nat.digits 2 n).take i) +
            (if (lbits n)[i]'(by omega) then (2 : ℕ) ^ i else 0) := by
        rw [ofDigits_take_succ (by
          have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
          omega)]
        rw [hstep_bit]
      rw [hof]
    · have hi5 : i = 5 := by omega
      subst hi5
      rw [if_neg (by norm_num : ¬ (5 + 1 < 6))]
      rw [if_pos (by norm_num : (5 : ℕ) < 6)]
      have h5step : lstep (.buf (Nat.ofDigits 2 ((Nat.digits 2 n).take 5)) 5)
          ((lbits n)[5]'(by omega)) =
          .kk (Nat.ofDigits 2 ((Nat.digits 2 n).take 5) +
            (if (lbits n)[5]'(by omega) then 2 ^ 5 else 0)) false false := by
        simp [lstep]
      rw [h5step]
      congr 2
      have hof6 : Nat.ofDigits 2 ((Nat.digits 2 n).take 6) =
          Nat.ofDigits 2 ((Nat.digits 2 n).take 5) +
            (if (lbits n)[5]'(by omega) then (2 : ℕ) ^ 5 else 0) := by
        rw [ofDigits_take_succ (by
          have hlen : (lbits n).length = (Nat.digits 2 n).length := by simp [lbits]
          omega)]
        rw [hstep_bit]
      exact hof6.symm

/-- 6 位分解：lbits n = take 6 ++ drop 6。 -/
private lemma lbits_split6 (n : ℕ) :
    lbits n = (lbits n).take 6 ++ (lbits n).drop 6 :=
  (List.take_append_drop 6 (lbits n)).symm

/-- kk 段 v2 奇偶（带任意初 tz 的版本）：
    从 (.kk b false tz0) 读完 lbits K 后，tz 终值 = tz0 XOR (decide (Odd v2(K))) 的 Bool 形，
    且 seen 终值 = (K ≠ 0)。
    关键：带 tz0 参数的归纳使偶首位步可直接套用 ih。 -/
private lemma kk_v2_parity_aux (b : ℕ) (tz0 : Bool) (K : ℕ) :
    ∃ seen tz, List.foldl lstep (.kk b false tz0) (lbits K) = .kk b seen tz ∧
      (seen = true ↔ K ≠ 0) ∧
      (K ≠ 0 → tz = Bool.xor tz0 (decide (Odd (K.factorization 2)))) ∧
      (K = 0 → tz = tz0) := by
  induction K using Nat.strong_induction_on generalizing tz0 with
  | _ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · exact ⟨false, tz0, by simp [lbits], by simp, by simp, fun _ => rfl⟩
    · have hcons : lbits K = (K % 2 != 0) :: lbits (K / 2) := lbits_cons hK0
      by_cases hodd : Odd K
      · have hfact : K.factorization 2 = 0 := by
          obtain ⟨m, hm⟩ := hodd
          apply Nat.factorization_eq_zero_of_not_dvd
          omega
        have hbit : (K % 2 != 0) = true := by
          obtain ⟨m, hm⟩ := hodd
          have h1 : K % 2 = 1 := by omega
          simp [h1]
        rw [hcons, hbit, List.foldl_cons]
        have hstep : lstep (.kk b false tz0) true = .kk b true tz0 := by simp [lstep]
        rw [hstep, kk_fold_seen_true]
        refine ⟨true, tz0, rfl, by simp [hK0.ne'], ?_, by simp [hK0.ne']⟩
        intro _
        rw [hfact]
        simp
      · have hevenK : Even K := Nat.not_odd_iff_even.mp hodd
        have hbit : (K % 2 != 0) = false := by
          rcases Nat.mod_two_eq_zero_or_one K with h | h
          · simp [h]
          · exfalso; apply hodd; exact ⟨K / 2, by omega⟩
        have hKhalfpos : 0 < K / 2 := by
          obtain ⟨m, hm⟩ := hevenK
          omega
        have hKhalf : K / 2 ≠ 0 := by omega
        obtain ⟨seen', tz', hfold', hseen', htz', htz0'⟩ :=
          ih (tz0 := !tz0) (K / 2) (Nat.div_lt_self hK0 (by norm_num))
        rw [hcons, hbit, List.foldl_cons]
        have hstep : lstep (.kk b false tz0) false = .kk b false (!tz0) := by simp [lstep]
        rw [hstep]
        refine ⟨seen', tz', hfold', ?_, ?_, ?_⟩
        · constructor
          · intro h1
            rw [hseen'] at h1
            exact fun h2 => (by omega : K ≠ 0) h2
          · intro _
            exact (hseen').mpr hKhalf
        · intro _
          have htzK := htz' hKhalf
          have hKeq : K = 2 * (K / 2) := by
            obtain ⟨m, hm⟩ := hevenK
            omega
          have hfact : K.factorization 2 = (K / 2).factorization 2 + 1 := by
            conv_lhs => rw [hKeq]
            have hmul := Nat.factorization_mul (show (2 : ℕ) ≠ 0 by norm_num) hKhalf
            have hmul2 := congrFun (congrArg DFunLike.coe hmul) 2
            simp only [Finsupp.add_apply] at hmul2
            have h2 : (2 : ℕ).factorization 2 = 1 := by
              rw [show (2 : ℕ) = 2 ^ 1 by norm_num]
              exact Nat.factorization_pow_self Nat.prime_two
            rw [h2] at hmul2
            omega
          rw [htzK, hfact]
          by_cases hpar : Odd ((K / 2).factorization 2)
          · have hnot : ¬ Odd (((K / 2).factorization 2) + 1) := by
              rw [Nat.odd_add_one]
              exact not_not_intro hpar
            cases tz0 <;> simp [hpar, hnot]
          · have hodd2 : Odd (((K / 2).factorization 2) + 1) := by
              rw [Nat.odd_add_one]
              exact hpar
            cases tz0 <;> simp only [hpar, hodd2, decide_true, decide_false, Bool.xor_true, Bool.xor_false]
        · intro hK0eq
          exact absurd hK0eq (by omega)

/-- kk 段 v2 奇偶（tz0 = false 特例）：tz = decide (Odd v2(K))。 -/
private lemma kk_v2_parity (b : ℕ) (K : ℕ) :
    ∃ seen tz, List.foldl lstep (.kk b false false) (lbits K) = .kk b seen tz ∧
      (seen = true ↔ K ≠ 0) ∧
      (K ≠ 0 → tz = decide (Odd (K.factorization 2))) := by
  obtain ⟨seen, tz, h1, h2, h3, -⟩ := kk_v2_parity_aux b false K
  exact ⟨seen, tz, h1, h2, fun hK => by simpa using h3 hK⟩

/-- lrun 终态形状（小段 n < 64）：位数 ≤ 5 时 buf n len；位数 = 6 时 kk n false false。 -/
private lemma lrun_small_shape {n : ℕ} (hn : n < 64) :
    lrun n = if (lbits n).length < 6
      then .buf (Nat.ofDigits 2 ((Nat.digits 2 n).take (lbits n).length)) (lbits n).length
      else .kk (Nat.ofDigits 2 ((Nat.digits 2 n).take 6)) false false := by
  have hlen : (lbits n).length ≤ 6 := lbits_length_le hn
  by_cases hlt : (lbits n).length < 6
  · rw [if_pos hlt]
    have h := buf_fold_take (n := n) (i := (lbits n).length) (by omega) (le_refl _)
    rw [List.take_of_length_le (by omega : (lbits n).length ≤ (lbits n).length)] at h
    unfold lrun
    rw [if_pos hlt] at h
    exact h
  · have hlen6 : (lbits n).length = 6 := by omega
    rw [if_neg hlt]
    have h := buf_fold_take (n := n) (i := 6) (by omega) (by omega)
    unfold lrun
    rw [if_neg (by norm_num : ¬ ((6 : ℕ) < 6))] at h
    have ht6 : (lbits n).take 6 = lbits n := by
      rw [← hlen6]
      exact List.take_of_length_le (le_refl _)
    rw [ht6] at h
    exact h

/-- digits drop 6 = digits (n / 64)：经 ofDigits_div_pow 与 digits_ofDigits。
    末位非零：drop 6 非空当 n ≥ 64 时，末位 = 原 digits 末位 ≠ 0。 -/
private lemma digits_drop6 {n : ℕ} (hn : 64 ≤ n) :
    (Nat.digits 2 n).drop 6 = Nat.digits 2 (n / 64) := by
  have hdiv : n / 64 = Nat.ofDigits 2 ((Nat.digits 2 n).drop 6) := by
    have h := Nat.self_div_pow_eq_ofDigits_drop (p := 2) 6 n (by norm_num)
    have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rwa [h64] at h
  have hlast : ∀ hne : (Nat.digits 2 n).drop 6 ≠ [],
      ((Nat.digits 2 n).drop 6).getLast hne ≠ 0 := by
    intro hne
    have hne2 : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hsplit : Nat.digits 2 n =
        (Nat.digits 2 n).take 6 ++ (Nat.digits 2 n).drop 6 :=
      (List.take_append_drop 6 _).symm
    have hgl : (Nat.digits 2 n).getLast hne2 =
        ((Nat.digits 2 n).drop 6).getLast hne := by
      have hne3 : (Nat.digits 2 n).take 6 ++ (Nat.digits 2 n).drop 6 ≠ [] :=
        hsplit ▸ hne2
      have h1 := congrArg (fun l : List ℕ => l.getLastD 0) hsplit
      have hgetD : ∀ (l : List ℕ) (h : l ≠ []) (d : ℕ), l.getLastD d = l.getLast h := by
        intro l h d
        induction l generalizing d with
        | nil => exact absurd rfl h
        | cons a as ih =>
          cases as with
          | nil =>
            simp [List.getLastD_cons]
          | cons b bs =>
            have h1 : ((a :: b :: bs).getLastD d) = ((b :: bs).getLastD a) :=
              List.getLastD_cons
            have h2 : ((b :: bs).getLastD a) = (b :: bs).getLast (by simp) :=
              ih (by simp) a
            have h3 : (a :: b :: bs).getLast (by simp) = (b :: bs).getLast (by simp) :=
              List.getLast_cons _
            rw [h1, h2, h3]
      have e1 : (Nat.digits 2 n).getLastD 0 = (Nat.digits 2 n).getLast hne2 :=
        hgetD _ _ 0
      have e2 : ((Nat.digits 2 n).take 6 ++ (Nat.digits 2 n).drop 6).getLastD 0 =
          ((Nat.digits 2 n).drop 6).getLast hne := by
        rw [hgetD _ hne3 0, List.getLast_append_of_right_ne_nil _ _ hne]
      rw [e1, e2] at h1
      exact h1
    rw [← hgl]
    exact Nat.getLast_digit_ne_zero 2 (by omega)
  rw [hdiv]
  have hdig := Nat.digits_ofDigits (b := 2) (by norm_num) (L := (Nat.digits 2 n).drop 6)
    (fun l hl => Nat.digits_lt_base (by norm_num) (List.mem_of_mem_drop hl)) hlast
  exact hdig.symm

/-- lbits drop 6 = lbits (n / 64)。 -/
private lemma lbits_drop6 {n : ℕ} (hn : 64 ≤ n) :
    (lbits n).drop 6 = lbits (n / 64) := by
  unfold lbits
  have hdm : ∀ (l : List ℕ) (k : ℕ),
      (l.map (fun d => d != 0)).drop k = (l.drop k).map (fun d => d != 0) := by
    intro l k
    induction l generalizing k with
    | nil => cases k <;> rfl
    | cons d ds ih =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.map_cons, List.drop_cons]
        exact ih k
  rw [hdm, digits_drop6 hn]

/-- lrun 终态形状（大段 n ≥ 64）：kk (n % 64) true tz，tz = decide (Odd v2(n/64))。 -/
private lemma lrun_large_shape {n : ℕ} (hn : 64 ≤ n) :
    ∃ tz, lrun n = .kk (n % 64) true tz ∧ tz = decide (Odd ((n / 64).factorization 2)) := by
  have hlen6 : 6 ≤ (lbits n).length := lbits_length_ge hn
  have htake := buf_fold_take (n := n) (i := 6) (by omega) hlen6
  rw [if_neg (by norm_num : ¬ ((6 : ℕ) < 6))] at htake
  have hmod6 : Nat.ofDigits 2 ((Nat.digits 2 n).take 6) = n % 64 := by
    have h := ofDigits_take_mod (n := n) (i := 6) (by
      have hlen2 : (Nat.digits 2 n).length = (lbits n).length := by simp [lbits]
      omega)
    have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rwa [h64] at h
  rw [hmod6] at htake
  have hsplit : lbits n = (lbits n).take 6 ++ (lbits n).drop 6 := (List.take_append_drop 6 _).symm
  have hdrop_eq : (lbits n).drop 6 = lbits (n / 64) := lbits_drop6 hn
  have hdrop_ne : (lbits n).drop 6 ≠ [] := by
    rw [hdrop_eq]
    exact lbits_ne_nil (by
      have hpos : 0 < n / 64 := Nat.div_pos hn (by norm_num)
      omega)
  obtain ⟨seen', tz', hfold', hseen', htz'⟩ := kk_v2_parity (n % 64) (n / 64)
  have hKne : n / 64 ≠ 0 := by
    have hpos : 0 < n / 64 := Nat.div_pos hn (by norm_num)
    omega
  have htzval : tz' = decide (Odd ((n / 64).factorization 2)) := htz' hKne
  have hseenval : seen' = true := (hseen').mpr hKne
  unfold lrun
  rw [hsplit, List.foldl_append, htake, hdrop_eq, hfold', hseenval]
  exact ⟨tz', rfl, htzval⟩

/-- 可达状态界：buf 段 b < 64、i < 6；kk 段 b < 64。 -/
private lemma lrun_bound (n : ℕ) :
    (∃ b i, lrun n = .buf b i ∧ b < 64 ∧ b < 2 ^ i ∧ i < 6) ∨
    (∃ b seen tz, lrun n = .kk b seen tz ∧ b < 64 ∧ (seen = true ∨ 32 ≤ b)) := by
  rcases Nat.lt_or_ge n 64 with hn | hn
  · have h := lrun_small_shape hn
    by_cases hlt : (lbits n).length < 6
    · left
      rw [if_pos hlt] at h
      refine ⟨_, (lbits n).length, h, ?_, ?_, hlt⟩
      · have hof : Nat.ofDigits 2 ((Nat.digits 2 n).take (lbits n).length) = n := by
          have htake : (Nat.digits 2 n).take (lbits n).length = Nat.digits 2 n := by
            have hlen : (Nat.digits 2 n).length = (lbits n).length := by simp [lbits]
            rw [← hlen]
            exact List.take_of_length_le (le_refl _)
          rw [htake, Nat.ofDigits_digits]
        omega
      · have hof : Nat.ofDigits 2 ((Nat.digits 2 n).take (lbits n).length) = n := by
          have htake : (Nat.digits 2 n).take (lbits n).length = Nat.digits 2 n := by
            have hlen : (Nat.digits 2 n).length = (lbits n).length := by simp [lbits]
            rw [← hlen]
            exact List.take_of_length_le (le_refl _)
          rw [htake, Nat.ofDigits_digits]
        have hle : (lbits n).length ≤ (Nat.digits 2 n).length := by
          have hlen : (Nat.digits 2 n).length = (lbits n).length := by simp [lbits]
          omega
        have hmod := ofDigits_take_mod (n := n) (i := (lbits n).length) hle
        rw [hmod]
        exact Nat.mod_lt _ (by positivity)
    · right
      rw [if_neg hlt] at h
      have hlen6 : (lbits n).length = 6 := by
        have hle : (lbits n).length ≤ 6 := lbits_length_le hn
        omega
      have hof : Nat.ofDigits 2 ((Nat.digits 2 n).take 6) = n := by
        have htake : (Nat.digits 2 n).take 6 = Nat.digits 2 n := by
          have hlen : (Nat.digits 2 n).length = (lbits n).length := by simp [lbits]
          have hle6 : 6 ≤ (Nat.digits 2 n).length := by omega
          have ht6 : (Nat.digits 2 n).take (Nat.digits 2 n).length = Nat.digits 2 n :=
            List.take_of_length_le (le_refl _)
          have h6eq : (Nat.digits 2 n).length = 6 := by omega
          rw [← h6eq]
          exact ht6
        rw [htake, Nat.ofDigits_digits]
      have hge32 : 32 ≤ n := by
        have h2 := Nat.lt_digits_length_iff (b := 2) (k := 5) (by norm_num) n
        have hlen5 : 5 < (Nat.digits 2 n).length := by
          have hlen : (Nat.digits 2 n).length = (lbits n).length := by simp [lbits]
          omega
        have h3 := h2.mp hlen5
        norm_num at h3 ⊢
        omega
      exact ⟨n, false, false, by rw [h]; rw [hof], by omega, Or.inr hge32⟩
  · right
    obtain ⟨tz, hshape, -⟩ := lrun_large_shape hn
    exact ⟨n % 64, true, tz, hshape, Nat.mod_lt _ (by norm_num), Or.inl rfl⟩

/-- 有限状态编码示例（Main 用的 Finite 实例来源）：
    把 LState 映到 Fin 64 × Fin 6 × Bool × Bool 的可达部分。 -/
def encodeState : LState → (Fin 64 × Fin 6 × Bool × Bool)
  | .buf b i => (⟨b % 64, Nat.mod_lt _ (by norm_num)⟩, ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩, false, false)
  | .kk b seen tz => (⟨b % 64, Nat.mod_lt _ (by norm_num)⟩, ⟨0, by norm_num⟩, seen, tz)

/-- lrun 可达状态的 encodeState 单射（在 lrun_bound 界下）。 -/
private lemma encode_inj_bound {s t : LState}
    (hs : (∃ b i, s = .buf b i ∧ b < 64 ∧ b < 2 ^ i ∧ i < 6) ∨
      (∃ b seen tz, s = .kk b seen tz ∧ b < 64 ∧ (seen = true ∨ 32 ≤ b)))
    (ht : (∃ b i, t = .buf b i ∧ b < 64 ∧ b < 2 ^ i ∧ i < 6) ∨
      (∃ b seen tz, t = .kk b seen tz ∧ b < 64 ∧ (seen = true ∨ 32 ≤ b)))
    (h : encodeState s = encodeState t) : s = t := by
  rcases hs with ⟨b1, i1, rfl, hb1, hb1pow, hi1⟩ | ⟨b1, se1, tz1, rfl, hb1, hse1⟩ <;>
  rcases ht with ⟨b2, i2, rfl, hb2, hb2pow, hi2⟩ | ⟨b2, se2, tz2, rfl, hb2, hse2⟩
  · simp only [encodeState, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -, -⟩ := h
    have hb : b1 = b2 := by
      have e1 : (⟨b1 % 64, Nat.mod_lt _ (by norm_num)⟩ : Fin 64) = ⟨b2 % 64, Nat.mod_lt _ (by norm_num)⟩ := h1
      have := congrArg Fin.val e1
      simp only at this
      rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at this
      exact this
    have hi : i1 = i2 := by
      have e2 : (⟨i1 % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = ⟨i2 % 6, Nat.mod_lt _ (by norm_num)⟩ := h2
      have := congrArg Fin.val e2
      simp only at this
      rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at this
      exact this
    rw [hb, hi]
  · simp only [encodeState, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hv := congrArg Fin.val h2
    simp only [] at hv
    have hvi : i1 % 6 = 0 := hv
    have hb : b1 = b2 := by
      have e1 : (⟨b1 % 64, Nat.mod_lt _ (by norm_num)⟩ : Fin 64) =
          ⟨b2 % 64, Nat.mod_lt _ (by norm_num)⟩ := h1
      have := congrArg Fin.val e1
      simp only [] at this
      rwa [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at this
    have hse2' : se2 = false := h3.symm
    have htz2' : tz2 = false := h4.symm
    rcases hse2 with hh | hh
    · rw [hse2'] at hh
      exact absurd hh (by simp)
    · exfalso
      have h32 : 32 ≤ b2 := hh
      have hb_eq : b1 = b2 := hb
      have hi1eq : i1 = 0 := by omega
      rw [hi1eq] at hb1pow
      norm_num at hb1pow
      omega
  · simp only [encodeState, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hv := congrArg Fin.val h2
    simp only [] at hv
    have hvi : i2 % 6 = 0 := hv.symm
    have hb : b1 = b2 := by
      have e1 : (⟨b1 % 64, Nat.mod_lt _ (by norm_num)⟩ : Fin 64) =
          ⟨b2 % 64, Nat.mod_lt _ (by norm_num)⟩ := h1
      have := congrArg Fin.val e1
      simp only [] at this
      rwa [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at this
    have hse1' : se1 = false := h3
    have htz1' : tz1 = false := h4
    rcases hse1 with hh | hh
    · rw [hse1'] at hh
      exact absurd hh (by simp)
    · exfalso
      have h32 : 32 ≤ b1 := hh
      have hb_eq : b1 = b2 := hb
      have hi2eq : i2 = 0 := by omega
      rw [hi2eq] at hb2pow
      norm_num at hb2pow
      omega
  · simp only [encodeState, Prod.mk.injEq] at h
    obtain ⟨h1, -, h3, h4⟩ := h
    have hb : b1 = b2 := by
      have e1 : (⟨b1 % 64, Nat.mod_lt _ (by norm_num)⟩ : Fin 64) = ⟨b2 % 64, Nat.mod_lt _ (by norm_num)⟩ := h1
      have := congrArg Fin.val e1
      simp only at this
      rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at this
      exact this
    rw [hb, h3, h4]

theorem lrun_spec {n : ℕ} (hn : n < 64) :
    lout (lrun n) = a55small.getD n 0 := by
  have h : ∀ m < 64, lout (lrun m) = a55small.getD m 0 := by decide
  exact h n hn
-- 来源: proof.txt §4 不变量的 LSB 版（buf 段）；n<64 时位数 ≤6，buf 段输出即 a55small[n]。

theorem lrun_spec_ge {n : ℕ} (hn : 64 ≤ n) :
    lout (lrun n) = (Lof (if Even ((n / 64).factorization 2) then (-1 : ℤ) else 1)).getD (n % 64) 0 := by
  obtain ⟨tz, hshape, htz⟩ := lrun_large_shape hn
  rw [hshape]
  have hlout : lout (.kk (n % 64) true tz) =
      (Lof (if tz then (1 : ℤ) else -1)).getD (n % 64) 0 := rfl
  rw [hlout, htz]
  by_cases hodd : Odd ((n / 64).factorization 2)
  · have hev : ¬ Even ((n / 64).factorization 2) := Nat.not_even_iff_odd.mpr hodd
    rw [if_neg hev]
    simp [hodd]
  · have hev : Even ((n / 64).factorization 2) := Nat.not_odd_iff_even.mp hodd
    rw [if_pos hev]
    simp [hodd]
-- 来源: proof.txt §4 公式 a(n) = L_{rho(K)}[n mod 64]（K=n/64）+ 引理 6；
-- LSB 不变量：tz = (v2(K) mod 2 = 1)，seen = true，buf 冻结 = n mod 64。

theorem lrun_zero : lout (lrun 0) = 0 := by decide
-- 来源: Lean 约定 a55 0 = 0（h 0 = 0，Nat 除以 0 得 0）；run 停在初态 .buf 0 0，a55small[0]=0。

theorem lrun_one_four : lout (lrun 1) = 0 ∧ lout (lrun 4) = 0 := by decide
-- 来源: Lean 约定 a55 1 = |(h 1)|/|(h 0)| = 1/0 = 0；a55 4 = |h 4|/|h 3| = 1/0 = 0（h 3 = 0）。

/-- LSB 自动机正确性（与块值公式的接口）：
    对任意满足「n<64 取 a55small、n≥64 取 L_{rho(n/64)}[n%64]」的函数 f，
    f n = lout (lrun n)。Main 模块用此条把 a55 识别为该函数。
    来源: proof.txt §4 位级自动机不变量（第 156-172 行）LSB 对应；
    Python 复算 run-lsb.log（n < 2^16 零失配）。 -/
theorem lout_lrun_eq {f : ℕ → ℕ}
    (hsmall : ∀ n < 64, f n = a55small.getD n 0)
    (hbig : ∀ n, 64 ≤ n → f n =
      (Lof (if Even ((n / 64).factorization 2) then (-1 : ℤ) else 1)).getD (n % 64) 0) :
    ∀ n, f n = lout (lrun n) := by
  intro n
  rcases Nat.lt_or_ge n 64 with hn | hn
  · rw [hsmall n hn, lrun_spec hn]
  · rw [hbig n hn, lrun_spec_ge hn]

/-- 状态空间有限性：lrun 的可达状态都落在有限集内。
    本蓝图用通用机制代替：lstep/lout 的状态类型 LState 本身无限
    （buf 的 b、i 可任意），但可达子集在通用引理中被替换为
    「以 runFrom c (c<2^e) 为初态的函数族」——见 LU55_Kernel.kernel_finite
    的应用接口 seqOf_eq_lout_lrun：kernel 元只依赖 runFrom 的初态，
    而初态取遍 LState 仍可能无限，故在 Main 中改用等价的有限状态编码
    （buf 段 i<6、b<64；kk 段 b<64、seen/tz 有限）做 Finite 实例。
    来源: proof.txt §4 "状态数与位级转移表即未尽项 3 的严格构造"。 -/
theorem lrun_range_finite :
    Set.Finite (Set.range lrun) := by
  have hfin : (Set.range encodeState).Finite := Set.finite_univ.subset (Set.subset_univ _)
  have himg : (encodeState '' Set.range lrun) ⊆ Set.range encodeState := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have himgfin : (encodeState '' Set.range lrun).Finite := hfin.subset himg
  have hinj : Set.InjOn encodeState (Set.range lrun) := by
    intro s hs t ht hst
    obtain ⟨ns, rfl⟩ := hs
    obtain ⟨nt, rfl⟩ := ht
    rcases lrun_bound ns with hs' | hs' <;> rcases lrun_bound nt with ht' | ht'
    · exact encode_inj_bound (Or.inl hs') (Or.inl ht') hst
    · exact encode_inj_bound (Or.inl hs') (Or.inr ht') hst
    · exact encode_inj_bound (Or.inr hs') (Or.inl ht') hst
    · exact encode_inj_bound (Or.inr hs') (Or.inr ht') hst
  exact himgfin.of_finite_image hinj

theorem encodeState_inj_on_reachable {s t : LState}
    (hs : s ∈ Set.range lrun) (ht : t ∈ Set.range lrun)
    (h : encodeState s = encodeState t) : s = t := by
  obtain ⟨ns, rfl⟩ := hs
  obtain ⟨nt, rfl⟩ := ht
  rcases lrun_bound ns with hs' | hs' <;> rcases lrun_bound nt with ht' | ht'
  · exact encode_inj_bound (Or.inl hs') (Or.inl ht') h
  · exact encode_inj_bound (Or.inl hs') (Or.inr ht') h
  · exact encode_inj_bound (Or.inr hs') (Or.inl ht') h
  · exact encode_inj_bound (Or.inr hs') (Or.inr ht') h
-- 来源: 可达状态的 b<64、buf 段 i<6 由 lrun 不变量给出；其余分量恒等。

end LU2109
