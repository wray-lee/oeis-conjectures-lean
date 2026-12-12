import Proofs.EJC_28_3_P12_NcA_Defs
import Proofs.EJC_28_3_P12_GenM_Bridge
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat

/-!
# r31 NcA 桥引理与纯算术引理（第一阶段）

冻结定义在 `EJC_28_3_P12_NcA_Defs` 中原样给出（对应 `stmt.py` 的
`_bpart`、`_stair`、`_E`、`base_j0`、`sc_stmt`）。本文件只证与纸面证明
§3–§5 无关的部分：`bPart` 刻画、`stairH` 规格、`eCountH`/`epsH`/`scH`
的 Prop 与求和改写、`baseH` 减法不截断。
-/

namespace EJC28P12

/-! ### (a) fuel 足够性与 `stripAux` 规格 -/

/-- (a) `stripAux` 的 fuel 足够性：`fuel ≥ n`、`n ≠ 0`、`1 < p` 时，
`stripAux p n B fuel` 除尽 `n` 中的全部因子 `p`，返回
`(n / p ^ multiplicity p n, B * p ^ multiplicity p n)`。
纸面出处：冻结件 `stripAux` 定义，`stmt.py` 的 `_bpart` 内层 while 循环；
fuel 取 `n` 时步数 `multiplicity p n ≤ n` 不溢出。 -/
lemma stripAux_eq (p n B : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    ∀ fuel : ℕ, n ≤ fuel →
      stripAux p n B fuel = (n / p ^ multiplicity p n, B * p ^ multiplicity p n) := by
  intro fuel
  induction fuel generalizing n B with
  | zero =>
    intro hfuel
    omega
  | succ fuel ih =>
    intro hfuel
    have heq : stripAux p n B (fuel + 1) =
        (if n ≠ 0 ∧ n % p = 0 then stripAux p (n / p) (B * p) fuel else (n, B)) := rfl
    by_cases hdiv : p ∣ n
    · have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
      rw [heq]
      simp only [hn, hmod, and_true, ↓reduceIte]
      have hppos : 0 < p := by omega
      have hple : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
      have hpn : n / p ≠ 0 := (Nat.div_pos hple hppos).ne'
      have hle : n / p ≤ fuel := by
        have h1 : n / p ≤ n / 2 := Nat.div_le_div_left hp (show 0 < 2 by norm_num)
        have h2 : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        omega
      have h1ge : 1 ≤ multiplicity p n := by
        rw [← Nat.pow_dvd_iff_le_multiplicity hp.ne' hn, pow_one]
        exact hdiv
      have hmult : multiplicity p (n / p) = multiplicity p n - 1 := by
        obtain ⟨n', hn'⟩ := hdiv
        have hnn' : n' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hn'
          exact hn hn'
        have hn'p : n / p = n' := by
          rw [hn', Nat.mul_div_cancel_left _ hppos]
        have h2 : multiplicity p n = multiplicity p n' + 1 := by
          have h3 : n = p * n' := by rw [hn', Nat.mul_comm]
          rw [h3, multiplicity_base_mul hp hnn']
        rw [hn'p]
        omega
      rw [ih (n / p) (B * p) hpn hle]
      obtain ⟨m, hm⟩ : ∃ m, multiplicity p n = m + 1 :=
        ⟨multiplicity p n - 1, by omega⟩
      have hpow1 : p ^ multiplicity p (n / p) = p ^ m := by
        rw [hmult, hm]
        simp
      have hdiv' : (n / p) / p ^ multiplicity p (n / p) = n / p ^ multiplicity p n := by
        rw [hpow1, hm, pow_succ, Nat.div_div_eq_div_mul]
        ring_nf
      rw [hdiv', if_pos hn]
      congr 1
      rw [hpow1, hm, pow_succ]
      ring
    · have hmod : ¬ n % p = 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
      rw [heq]
      simp only [hn, hmod, and_false, ↓reduceIte]
      have hm0 : multiplicity p n = 0 := by
        rw [Nat.multiplicity_eq_zero_iff]
        exact Or.inr (Or.inr hdiv)
      rw [hm0]
      simp

/-- (a) `stripDivisors` 在 fuel ≥ 1 时的展开：`p ∣ b` 时调用 `stripAux`（fuel 取 n），
否则原样返回。
纸面出处：冻结件 `stripDivisors` 定义，`stmt.py` 的 `_bpart` 中 `if b % p == 0` 分支。 -/
lemma stripDivisors_succ (b p n B fuel : ℕ) :
    stripDivisors b p n B (fuel + 1) =
      (if b % p = 0 then stripAux p n B n else (n, B)) := rfl

/-- (a) `stripDivisors` 的规格：`1 < p`、`n ≠ 0` 时乘积保持；`p ∣ b` 时除尽因子 `p`
且 `p` 不再整除商；`¬ p ∣ b` 时原样返回。
纸面出处：冻结件 `stripDivisors` 定义，`stmt.py` 的 `_bpart` 内外层循环。 -/
lemma stripDivisors_spec (b p n B fuel : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    (stripDivisors b p n B (fuel + 1)).1 * (stripDivisors b p n B (fuel + 1)).2 = n * B ∧
    (p ∣ b → (stripDivisors b p n B (fuel + 1)).1 = n / p ^ multiplicity p n ∧
      (stripDivisors b p n B (fuel + 1)).2 = B * p ^ multiplicity p n ∧
      ¬ p ∣ (stripDivisors b p n B (fuel + 1)).1) ∧
    (¬ p ∣ b → stripDivisors b p n B (fuel + 1) = (n, B)) := by
  rw [stripDivisors_succ]
  by_cases hdvd : b % p = 0
  · simp only [hdvd, ↓reduceIte]
    have hpb : p ∣ b := Nat.dvd_of_mod_eq_zero hdvd
    rw [stripAux_eq p n B hp hn n le_rfl]
    have hpowdvd : p ^ multiplicity p n ∣ n := pow_multiplicity_dvd p n
    refine ⟨?_, fun _ => ⟨rfl, rfl, ?_⟩, fun h => absurd hpb h⟩
    · obtain ⟨m, hm⟩ := hpowdvd
      have hdiv_eq : n / p ^ multiplicity p n = m := by
        nth_rewrite 1 [hm]
        exact Nat.mul_div_cancel_left m (pow_pos (by omega) _)
      simp only [Prod.fst, Prod.snd, hdiv_eq]
      conv_rhs => rw [hm]
      ring
    · intro hcon
      have hle : p ^ (multiplicity p n + 1) ∣ n := by
        obtain ⟨m, hm⟩ := hpowdvd
        obtain ⟨t, ht⟩ := hcon
        have ht' : n / p ^ multiplicity p n = p * t := ht
        have hm2 : m = p * t := by
          have h1 : n / p ^ multiplicity p n = m := by
            nth_rewrite 1 [hm]
            exact Nat.mul_div_cancel_left m (pow_pos (by omega) _)
          rw [h1] at ht'
          exact ht'
        exact ⟨t, by rw [pow_succ]; nth_rewrite 1 [hm]; rw [hm2]; ring⟩
      rw [Nat.pow_dvd_iff_le_multiplicity hp.ne' hn] at hle
      omega
  · simp only [hdvd, ↓reduceIte]
    have hnpb : ¬ p ∣ b := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
    refine ⟨by simp, fun h => absurd h hnpb, ?_⟩
    intro _
    trivial

/-- (a) 素数整除幂：`q` 素、`q ∣ p ^ m`、`p` 素则 `q = p`（`m = 0` 时不可能）。
纸面出处：冻结件 `bPartLoop` 的合数步论证（`stmt.py` 的 `_bpart` 中合数 `p` 无贡献）。 -/
lemma prime_dvd_pow_eq (q p m : ℕ) (hq : q.Prime) (hp : p.Prime) (hm : 0 < m)
    (h : q ∣ p ^ m) : q = p := by
  have h1 : q ∣ p := hq.dvd_of_dvd_pow h
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp h1

/-- (a) 合数步 `stripAux` 恒等：`p` 合数、`p ∣ b`、且 `p` 的素因子都已从 `n` 除尽时，
`stripAux p n B n = (n, B)`（`multiplicity p n = 0`）。
纸面出处：冻结件 `bPartLoop` docstring「合数 `p` 整除 `b` 时其素因子已在更早步骤除尽」，
`stmt.py` 的 `_bpart` 内层 while 在合数 `p` 上不进入。 -/
lemma stripAux_eq_of_composite (p n B b : ℕ) (hp2 : 2 ≤ p) (hn : n ≠ 0)
    (hpb : p ∣ b) (hpp : ¬ p.Prime)
    (hcleared : ∀ q : ℕ, q.Prime → q ∣ p → ¬ q ∣ n) :
    stripAux p n B n = (n, B) := by
  by_cases hm : multiplicity p n = 0
  · have hnp : ¬ p ∣ n := by
      rw [Nat.multiplicity_eq_zero_iff] at hm
      rcases hm with h | h | h
      · omega
      · exact absurd h hn
      · exact h
    have hmod : ¬ n % p = 0 := fun h0 => hnp (Nat.dvd_of_mod_eq_zero h0)
    have heq0 : stripAux p n B 0 = (n, B) := rfl
    cases n with
    | zero => exact absurd rfl hn
    | succ n' =>
      have h1 : stripAux p (n' + 1) B (n' + 1) =
          (if (n' + 1) ≠ 0 ∧ (n' + 1) % p = 0 then
            stripAux p ((n' + 1) / p) (B * p) n' else ((n' + 1), B)) := rfl
      rw [h1]
      simp only [hn, hmod, and_false, ↓reduceIte]
  · exfalso
    have hmpos : 0 < multiplicity p n := Nat.pos_of_ne_zero hm
    have hpdvd : p ∣ n := by
      have h := pow_multiplicity_dvd p n
      have hle : p ^ 1 ∣ p ^ multiplicity p n := pow_dvd_pow p hmpos
      rw [pow_one] at hle
      exact dvd_trans hle h
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (show p ≠ 1 by omega)
    have hqle : q ≤ p := Nat.le_of_dvd (by omega) hqdvd
    have hqlt : q < p := by
      by_contra hcon
      have hqp : q = p := by omega
      exact hpp (hqp ▸ hq)
    have hqndvd : ¬ q ∣ n := hcleared q hq hqdvd
    exact hqndvd (dvd_trans hqdvd hpdvd)

/-- (a) `bPartLoop` 的归纳规格：`2 ≤ b`、`0 < k`、`2 ≤ p`、fuel `b + 2 - p`
足够走完 `p..b` 时，返回 `(n', B')` 满足 `n' ≠ 0`、积保持 `B' * n' = B * n`、
`B'` 的素因子整除 `b`，且已处理段 `r < p` 的 `b` 素因子不再整除 `n'`。
终点取 `p = b + 1` 时最后一条给出 `n'` 不被 `b` 的任何素因子整除。
纸面出处：冻结件 `bPartLoop`/`bPart` 定义（fuel 按步递减），`stmt.py` 的 `_bpart` 外层循环。 -/
lemma bPartLoop_spec (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (hk : 0 < k) :
    ∀ (fuel p n B : ℕ), 2 ≤ p → p ≤ b + 1 → b + 2 - p ≤ fuel → n ≠ 0 → 1 ≤ B →
      (∀ q : ℕ, q.Prime → q ∣ B → q ∣ b ∧ q < p) →
      (∀ r : ℕ, r.Prime → r ∣ b → r < p → ¬ r ∣ n) →
      (bPartLoop b p n B fuel).1 ≠ 0 ∧
      (bPartLoop b p n B fuel).2 * (bPartLoop b p n B fuel).1 = B * n ∧
        (∀ q : ℕ, q.Prime → q ∣ (bPartLoop b p n B fuel).2 → q ∣ b) ∧
        (∀ r : ℕ, r.Prime → r ∣ b → r ≤ b → ¬ r ∣ (bPartLoop b p n B fuel).1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p n B _ _ hfuel _ _ _ _
    omega
  | succ fuel ih =>
    intro p n B hp2 hpb hfuel hn hB hBlt hnlt
    have heq : bPartLoop b p n B (fuel + 1) =
        (if p ≤ b then
          let (n₁, B₁) := stripDivisors b p n B (n + 1)
          bPartLoop b (p + 1) n₁ B₁ fuel
         else (n, B)) := rfl
    by_cases hp : p ≤ b
    · rw [heq]
      simp only [hp, ↓reduceIte]
      have hfuel' : b + 2 - (p + 1) ≤ fuel := by omega
      by_cases hpp : p.Prime
      · obtain ⟨hmul, hspec, -⟩ := stripDivisors_spec b p n B n (by omega : 1 < p) hn
        by_cases hpb2 : p ∣ b
        · obtain ⟨hn1eq, hB1eq, hnp⟩ := hspec hpb2
          have hB1ge : 1 ≤ B * p ^ multiplicity p n := by
            have hpos : 0 < p ^ multiplicity p n := pow_pos (by omega) _
            nlinarith [hB, hpos]
          have hBlt' : ∀ q : ℕ, q.Prime → q ∣ B * p ^ multiplicity p n → q ∣ b ∧ q < p + 1 := by
            intro q hq hqdvd
            rcases (Nat.Prime.dvd_mul hq).mp hqdvd with hqB | hqp
            · obtain ⟨hqb, hqlt⟩ := hBlt q hq hqB
              exact ⟨hqb, by omega⟩
            · rcases Nat.eq_zero_or_pos (multiplicity p n) with hm0 | hmpos
              · rw [hm0, pow_zero] at hqp
                have := Nat.le_of_dvd one_pos hqp
                have hq2 : 2 ≤ q := hq.two_le
                omega
              · have hqeq : q = p := prime_dvd_pow_eq q p _ hq hpp hmpos hqp
                subst hqeq
                exact ⟨hpb2, by omega⟩
          have hstrip_eq : stripDivisors b p n B (n + 1) =
              (n / p ^ multiplicity p n, B * p ^ multiplicity p n) := by
            rw [stripDivisors_succ, if_pos (Nat.mod_eq_zero_of_dvd hpb2),
              stripAux_eq p n B (by omega : 1 < p) hn n le_rfl]
          have hnlt' : ∀ r : ℕ, r.Prime → r ∣ b → r < p + 1 → ¬ r ∣ n / p ^ multiplicity p n := by
            intro r hr hrb hrlt hrdvd
            have hpowdvd : p ^ multiplicity p n ∣ n := pow_multiplicity_dvd p n
            have hrn : r ∣ n := by
              obtain ⟨t, ht⟩ := hrdvd
              refine ⟨t * p ^ multiplicity p n, ?_⟩
              calc n = (n / p ^ multiplicity p n) * p ^ multiplicity p n :=
                    (Nat.div_mul_cancel hpowdvd).symm
                _ = r * (t * p ^ multiplicity p n) := by rw [ht]; ring
            rcases lt_or_eq_of_le (show r ≤ p by omega) with hlt | heq'
            · exact hnlt r hr hrb hlt hrn
            · have hreq : r = p := heq'
              subst hreq
              exact hnp (by rw [hstrip_eq]; exact hrdvd)
          rw [hstrip_eq]
          obtain ⟨h1, h2, h3, h4⟩ := ih (p + 1) (n / p ^ multiplicity p n)
            (B * p ^ multiplicity p n) (by omega) (by omega) hfuel'
            (by
              have hle : p ^ multiplicity p n ≤ n :=
                Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_multiplicity_dvd p n)
              have hpos : 0 < p ^ multiplicity p n := pow_pos (by omega) _
              exact (Nat.div_pos hle hpos).ne') hB1ge hBlt' hnlt'
          refine ⟨h1, ?_, h3, h4⟩
          have h2' : (B * p ^ multiplicity p n) * (n / p ^ multiplicity p n) = B * n := by
            have h2'' := hmul
            rw [hn1eq, hB1eq] at h2''
            calc (B * p ^ multiplicity p n) * (n / p ^ multiplicity p n)
                = (n / p ^ multiplicity p n) * (B * p ^ multiplicity p n) := by ring
              _ = n * B := h2''
              _ = B * n := by ring
          rw [h2, h2']
        · obtain ⟨-, -, hident⟩ := stripDivisors_spec b p n B n (by omega : 1 < p) hn
          rw [hident hpb2]
          have hBlt' : ∀ q : ℕ, q.Prime → q ∣ B → q ∣ b ∧ q < p + 1 := by
            intro q hq hqB
            obtain ⟨hqb, hqlt⟩ := hBlt q hq hqB
            exact ⟨hqb, by omega⟩
          have hnlt' : ∀ r : ℕ, r.Prime → r ∣ b → r < p + 1 → ¬ r ∣ n := by
            intro r hr hrb hrlt hrdvd
            rcases lt_or_eq_of_le (show r ≤ p by omega) with hlt | heq'
            · exact hnlt r hr hrb hlt hrdvd
            · have hreq : r = p := heq'
              subst hreq
              exact hpb2 hrb
          obtain ⟨h1, h2, h3, h4⟩ := ih (p + 1) n B (by omega) (by omega) hfuel' hn hB hBlt' hnlt'
          exact ⟨h1, h2, h3, h4⟩
      · -- 合数 p：p 的素因子 < p 已除尽，stripAux 恒等
        by_cases hpb2 : p ∣ b
        · have hcleared : ∀ q : ℕ, q.Prime → q ∣ p → ¬ q ∣ n := by
            intro q hq hqdvd
            have hqle : q ≤ p := Nat.le_of_dvd (by omega) hqdvd
            have hqlt : q < p := by
              by_contra hcon
              have hqp : q = p := by omega
              exact hpp (hqp ▸ hq)
            exact hnlt q hq (dvd_trans hqdvd hpb2) hqlt
          have hstrip : stripDivisors b p n B (n + 1) = (n, B) := by
            have h1 : stripDivisors b p n B (n + 1) =
                (if b % p = 0 then stripAux p n B n else (n, B)) := rfl
            rw [h1, if_pos (Nat.mod_eq_zero_of_dvd hpb2),
              stripAux_eq_of_composite p n B b hp2 hn hpb2 hpp hcleared]
          rw [hstrip]
          have hBlt' : ∀ q : ℕ, q.Prime → q ∣ B → q ∣ b ∧ q < p + 1 := by
            intro q hq hqB
            obtain ⟨hqb, hqlt⟩ := hBlt q hq hqB
            exact ⟨hqb, by omega⟩
          have hnlt' : ∀ r : ℕ, r.Prime → r ∣ b → r < p + 1 → ¬ r ∣ n := by
            intro r hr hrb hrlt hrdvd
            rcases lt_or_eq_of_le (show r ≤ p by omega) with hlt | heq'
            · exact hnlt r hr hrb hlt hrdvd
            · have hreq : r = p := heq'
              exact hpp (hreq ▸ hr)
          obtain ⟨h1, h2, h3, h4⟩ := ih (p + 1) n B (by omega) (by omega) hfuel' hn hB hBlt' hnlt'
          exact ⟨h1, h2, h3, h4⟩
        · obtain ⟨-, -, hident⟩ := stripDivisors_spec b p n B n (by omega : 1 < p) hn
          rw [hident hpb2]
          have hBlt' : ∀ q : ℕ, q.Prime → q ∣ B → q ∣ b ∧ q < p + 1 := by
            intro q hq hqB
            obtain ⟨hqb, hqlt⟩ := hBlt q hq hqB
            exact ⟨hqb, by omega⟩
          have hnlt' : ∀ r : ℕ, r.Prime → r ∣ b → r < p + 1 → ¬ r ∣ n := by
            intro r hr hrb hrlt hrdvd
            rcases lt_or_eq_of_le (show r ≤ p by omega) with hlt | heq'
            · exact hnlt r hr hrb hlt hrdvd
            · have hreq : r = p := heq'
              subst hreq
              exact hpb2 hrb
          obtain ⟨h1, h2, h3, h4⟩ := ih (p + 1) n B (by omega) (by omega) hfuel' hn hB hBlt' hnlt'
          exact ⟨h1, h2, h3, h4⟩
    · rw [heq]
      simp only [hp, ↓reduceIte]
      have hpeq : p = b + 1 := by omega
      subst hpeq
      refine ⟨hn, trivial, ?_, ?_⟩
      · intro q hq hqB
        exact (hBlt q hq hqB).1
      · intro r hr hrb hrle
        exact hnlt r hr hrb (by omega)

/-- (a) `bPartLoop` 终点规格：入口 `p = 2`、fuel `b + 1` 走完 2..b 后，
返回 `(n', B')` 满足 `n' ≠ 0`、`B' * n' = k`、`B'` 的素因子整除 `b`、
`n'` 不被 `b` 的任何素因子整除。
纸面出处：冻结件 `bPart` 定义（fuel 取 `b + 1`），`stmt.py` 的 `_bpart` 外层循环走完。 -/
lemma bPartLoop_final (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    (bPartLoop b 2 k 1 (b + 1)).1 ≠ 0 ∧
    (bPartLoop b 2 k 1 (b + 1)).2 * (bPartLoop b 2 k 1 (b + 1)).1 = k ∧
      (∀ q : ℕ, q.Prime → q ∣ (bPartLoop b 2 k 1 (b + 1)).2 → q ∣ b) ∧
      (∀ r : ℕ, r.Prime → r ∣ b → ¬ r ∣ (bPartLoop b 2 k 1 (b + 1)).1) := by
  have h := bPartLoop_spec b hb k hk (b + 1) 2 k 1 (by norm_num) (by omega) (by omega)
    hk.ne' le_rfl (by
      intro q _ hqB
      rw [Nat.dvd_one] at hqB
      subst hqB
      exact ⟨one_dvd _, by norm_num⟩)
    (by
      intro r hr _ hrlt
      exfalso
      have hr2 : 2 ≤ r := hr.two_le
      omega)
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, by simpa using h2, h3, fun r hr hrb => h4 r hr hrb
    (Nat.le_of_dvd (by omega) hrb)⟩

/-- (a) `bPart b k` 的刻画：`2 ≤ b`、`0 < k` 时 `bPart b k ∣ k`、
`Nat.Coprime (k / bPart b k) b`、`bPart b k` 的每个素因子都整除 `b`。
纸面出处：冻结件 `bPart` 定义，`stmt.py` 的 `_bpart`（`B` 为 `b` 的素幂在 `k` 中的乘积）。 -/
lemma bPart_spec (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    bPart b k ∣ k ∧ Nat.Coprime (k / bPart b k) b ∧
      (∀ q : ℕ, q.Prime → q ∣ bPart b k → q ∣ b) := by
  obtain ⟨hn', hmul, hB', hcop⟩ := bPartLoop_final b k hb hk
  set B' := (bPartLoop b 2 k 1 (b + 1)).2 with hB'def
  set n' := (bPartLoop b 2 k 1 (b + 1)).1 with hn'def
  have hkdvd : B' ∣ k := ⟨n', hmul.symm⟩
  have hBpf : ∀ q : ℕ, q.Prime → q ∣ bPart b k → q ∣ b := hB'
  refine ⟨hkdvd, ?_, hBpf⟩
  have hB'pos : 0 < B' := by
    rcases Nat.eq_zero_or_pos B' with h0 | hpos
    · rw [h0, zero_mul] at hmul
      exact absurd hmul.symm hk.ne'
    · exact hpos
  have hdiv_eq : k / B' = n' :=
    (congrArg (fun x => x / B') hmul.symm).trans (Nat.mul_div_cancel_left _ hB'pos)
  rw [show bPart b k = B' from rfl] at *
  rw [hdiv_eq]
  apply Nat.coprime_of_dvd'
  intro q hq hqk hqb
  exact (hcop q hq hqb hqk).elim

/-- (a) 满足 `bPart` 刻画的数 `X` 的 factorization 逐点刻画：
素数 `q ∣ b` 时 `X.factorization q = k.factorization q`，
素数 `q ∤ b` 或非素时 `X.factorization q = 0`。
纸面出处：冻结件 `bPart` 定义的数学刻画 `∏_{p | b} p^{v_p(k)}`，`stmt.py` 的 `_bpart`。 -/
lemma factorization_eq_of_bPartSpec (b k X : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hkne : k ≠ 0) (hXdvd : X ∣ k) (hXcop : Nat.Coprime (k / X) b)
    (hXpf : ∀ q : ℕ, q.Prime → q ∣ X → q ∣ b)
    (hXne : X ≠ 0) (q : ℕ) :
    X.factorization q = if q.Prime ∧ q ∣ b then k.factorization q else 0 := by
  by_cases hq : q.Prime ∧ q ∣ b
  · rw [if_pos hq]
    obtain ⟨hqprime, hqb⟩ := hq
    have hmul : X * (k / X) = k := Nat.mul_div_cancel' hXdvd
    have hkXne : k / X ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hkne hmul.symm
    have hfac : k.factorization q = X.factorization q + (k / X).factorization q := by
      have h1 : (X * (k / X)).factorization q = X.factorization q + (k / X).factorization q := by
        rw [Nat.factorization_mul hXne hkXne, Finsupp.add_apply]
      rw [hmul] at h1
      exact h1
    have hzero : (k / X).factorization q = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]
      intro hdvd
      have hcopq : Nat.Coprime (k / X) q := by
        have h1 : Nat.Coprime (k / X) b := hXcop
        have h2 : q ∣ b := hqb
        have h3 : Nat.Coprime (k / X) q :=
          Nat.Coprime.of_dvd_right h2 h1
        exact h3
      have h1eq : Nat.gcd (k / X) q = 1 := hcopq
      have hdv1 : q ∣ Nat.gcd (k / X) q :=
        Nat.dvd_gcd hdvd (dvd_refl q)
      rw [h1eq] at hdv1
      have hqle : q ≤ 1 := Nat.le_of_dvd one_pos hdv1
      have hq2 : 2 ≤ q := hqprime.two_le
      omega
    omega
  · rw [if_neg hq]
    by_cases hqprime : q.Prime
    · have hqnb : ¬ q ∣ b := fun h => hq ⟨hqprime, h⟩
      by_contra hne
      have hpos : 0 < X.factorization q := Nat.pos_of_ne_zero hne
      have hqdvd : q ∣ X := (hqprime.dvd_iff_one_le_factorization hXne).mpr hpos
      exact hqnb (hXpf q hqprime hqdvd)
    · exact Nat.factorization_eq_zero_of_not_prime X hqprime

/-- (a) `bPart` 的唯一性：若 `B' ∣ k`、`Nat.Coprime (k / B') b`、
`B'` 的每个素因子都整除 `b`，则 `B' = bPart b k`（`2 ≤ b`、`0 < k`）。
纸面出处：冻结件 `bPart` 定义的数学刻画 `∏_{p | b} p^{v_p(k)}`，`stmt.py` 的 `_bpart`。 -/
lemma bPart_unique (b k B' : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hB'dvd : B' ∣ k) (hB'cop : Nat.Coprime (k / B') b)
    (hB'pf : ∀ q : ℕ, q.Prime → q ∣ B' → q ∣ b) :
    B' = bPart b k := by
  obtain ⟨hBdvd, hBcop, hBpf⟩ := bPart_spec b k hb hk
  have hkne : k ≠ 0 := hk.ne'
  have hBne : bPart b k ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := hBdvd
    rw [h0, zero_mul] at hm
    exact hkne hm
  have hB'ne : B' ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := hB'dvd
    rw [h0, zero_mul] at hm
    exact hkne hm
  apply Nat.eq_of_factorization_eq' hB'ne hBne
  ext q
  rw [factorization_eq_of_bPartSpec b k B' hb hk hkne hB'dvd hB'cop hB'pf hB'ne q,
    factorization_eq_of_bPartSpec b k (bPart b k) hb hk hkne hBdvd hBcop hBpf hBne q]

/-! ### (b) gcd 条件推出 `bPart` 非平凡 -/

/-- (b) `1 < Nat.gcd k b → 1 < bPart b k`（`0 < k`、`2 ≤ b`）：gcd 的素因子 `q`
同时整除 `k` 与 `b`，由刻画 `q ∣ bPart b k`，故 `bPart b k ≥ q ≥ 2`。
纸面出处：冻结件主定理 docstring 中 gcd 条件与 `1 < bPart` 的等价说明，
`stmt.py` 的 `_in_scope` 中 `math.gcd(k, b) > 1` 与 `B > 1` 两项。 -/
lemma one_lt_bPart_of_gcd (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hgcd : 1 < Nat.gcd k b) : 1 < bPart b k := by
  obtain ⟨hBdvd, hBcop, hBpf⟩ := bPart_spec b k hb hk
  have hkne : k ≠ 0 := hk.ne'
  have hBne : bPart b k ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := hBdvd
    rw [h0, zero_mul] at hm
    exact hkne hm
  obtain ⟨q, hqprime, hqgcd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd k b ≠ 1 by omega)
  have hqk : q ∣ k := dvd_trans hqgcd (Nat.gcd_dvd_left k b)
  have hqb : q ∣ b := dvd_trans hqgcd (Nat.gcd_dvd_right k b)
  have hfac := factorization_eq_of_bPartSpec b k (bPart b k) hb hk hkne hBdvd hBcop hBpf hBne q
  rw [if_pos ⟨hqprime, hqb⟩] at hfac
  have hpos : 0 < k.factorization q := hqprime.factorization_pos_of_dvd hkne hqk
  have hBpos : 0 < (bPart b k).factorization q := by omega
  have hqdvdB : q ∣ bPart b k := (hqprime.dvd_iff_one_le_factorization hBne).mpr hBpos
  have hqle : q ≤ bPart b k := Nat.le_of_dvd (Nat.pos_of_ne_zero hBne) hqdvdB
  have hq2 : 2 ≤ q := hqprime.two_le
  omega

/-! ### (c) 定理假设下的基本量 -/

/-- (c) 定理假设（`hb hk hbk hgcd hB` 同主定理）下的基本量：
`2 ≤ bPart b k`、`bPart b k < b`（由 `bPart ∣ b` 与 `¬ b ∣ k`）、
`bPart b k ≤ k`、`1 ≤ k / bPart b k`、`bPart b k * (k / bPart b k) = k`。
纸面出处：冻结件主定理假设，`stmt.py` 的 `_in_scope`（`B > 1`、`B ∣ b`）与底块公式中 `K0 ≥ 1`。 -/
lemma bPart_basic (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) :
    2 ≤ bPart b k ∧ bPart b k < b ∧ bPart b k ≤ k ∧
      1 ≤ k / bPart b k ∧ bPart b k * (k / bPart b k) = k := by
  have h1 := one_lt_bPart_of_gcd b k hb hk hgcd
  obtain ⟨hBdvd, -, -⟩ := bPart_spec b k hb hk
  have hBle_b : bPart b k ≤ b := Nat.le_of_dvd (by omega) hB
  have hBne_b : bPart b k ≠ b := by
    intro h
    apply hbk
    rw [h] at hBdvd
    exact hBdvd
  have hBk : bPart b k ≤ k := Nat.le_of_dvd hk hBdvd
  have hK0 : 1 ≤ k / bPart b k := Nat.div_pos hBk (by omega)
  have hmul : bPart b k * (k / bPart b k) = k := Nat.mul_div_cancel' hBdvd
  exact ⟨by omega, by omega, hBk, hK0, hmul⟩

/-! ### (d) `stairH` 规格 -/

/-- (d) `stairAux` 的 fuel 归纳规格：不变量取 `p = b ^ s` 与 `kk ≤ s + fuel`，
fuel 用尽时由 `b ^ (s+1) > kk` 仍给出右界不等式。
纸面出处：冻结件 `stairAux`/`stairH` 定义，`stmt.py` 的 `_stair` 内层循环。 -/
lemma stairAux_spec (b res kk : ℕ) (hb : 2 ≤ b) (hres : 1 ≤ res) (hreskk : res < kk) :
    ∀ (fuel s p t : ℕ), p = b ^ s → kk ≤ s + fuel →
      (stairAux b res kk s p fuel = some t ↔
        s ≤ t ∧ (res + 1) * b ^ t ≤ kk ∧ kk ≤ res * b ^ (t + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s p t hp hkkhs
    have hsge : kk ≤ s := by omega
    have hbpos : 0 < b := by omega
    have hbig : kk < b ^ (s + 1) := by
      have h1 : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (s + 1) ≤ b ^ (s + 1) := Nat.pow_le_pow_left hb _
      omega
    have hresb : kk ≤ res * b ^ (s + 1) := by
      have h1 : 1 * b ^ (s + 1) ≤ res * b ^ (s + 1) := Nat.mul_le_mul_right _ hres
      simp only [one_mul] at h1
      omega
    have heq : stairAux b res kk s p 0 =
        (if (res + 1) * p ≤ kk then some s else none) := rfl
    rw [heq]
    by_cases hleft : (res + 1) * p ≤ kk
    · rw [if_pos hleft]
      constructor
      · intro h
        have hts : s = t := Option.some.inj h
        subst hts
        refine ⟨le_rfl, ?_, hresb⟩
        rwa [hp] at hleft
      · rintro ⟨hst, hl, -⟩
        have hts : s = t := by
          by_contra hne
          have hlt : s < t := by omega
          have hle : b ^ (s + 1) ≤ b ^ t := Nat.pow_le_pow_right hbpos hlt
          have h1 : 1 * b ^ (s + 1) ≤ (res + 1) * b ^ t :=
            Nat.mul_le_mul (by omega) hle
          simp only [one_mul] at h1
          omega
        exact congrArg some hts
    · rw [if_neg hleft]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hst, hl, -⟩
      apply hleft
      rw [hp]
      have hle : b ^ s ≤ b ^ t := Nat.pow_le_pow_right hbpos hst
      have h1 : (res + 1) * b ^ s ≤ (res + 1) * b ^ t := Nat.mul_le_mul_left _ hle
      omega
  | succ fuel ih =>
    intro s p t hp hkkhs
    have hbpos : 0 < b := by omega
    have heq : stairAux b res kk s p (fuel + 1) =
        (if res * p * b < kk then stairAux b res kk (s + 1) (p * b) fuel
         else if (res + 1) * p ≤ kk then some s else none) := rfl
    by_cases hstep : res * p * b < kk
    · rw [heq, if_pos hstep]
      have hih := ih (s + 1) (p * b) t (by rw [hp, pow_succ]) (by omega)
      rw [hih]
      constructor
      · rintro ⟨h1, hl, hr⟩
        exact ⟨by omega, hl, hr⟩
      · rintro ⟨h1, hl, hr⟩
        refine ⟨?_, hl, hr⟩
        by_contra hcon
        have hteq : t = s := by omega
        rw [hteq] at hr
        have heq2 : res * b ^ (s + 1) = res * p * b := by rw [pow_succ, ← hp]; ring
        omega
    · rw [heq, if_neg hstep]
      by_cases hleft : (res + 1) * p ≤ kk
      · rw [if_pos hleft]
        constructor
        · intro h
          have hts : s = t := Option.some.inj h
          subst hts
          refine ⟨le_rfl, ?_, ?_⟩
          · rwa [hp] at hleft
          · have h1 : kk ≤ res * p * b := Nat.le_of_not_lt hstep
            have heq2 : res * b ^ (s + 1) = res * p * b := by rw [pow_succ, ← hp]; ring
            omega
        · rintro ⟨hst, hl, hr⟩
          have hts : s = t := by
            by_contra hne
            have hlt : s + 1 ≤ t := by omega
            have hle1 : res * b ^ (s + 1) ≤ res * b ^ t :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbpos hlt)
            have hpos : 0 < b ^ t := pow_pos hbpos t
            have hlt2 : res * b ^ t < (res + 1) * b ^ t := by
              have e : (res + 1) * b ^ t = res * b ^ t + b ^ t := by ring
              omega
            have hkkle : kk ≤ res * b ^ (s + 1) := by
              have h1 : kk ≤ res * p * b := Nat.le_of_not_lt hstep
              rw [pow_succ, ← hp]
              calc kk ≤ res * p * b := h1
                _ = res * (p * b) := by ring
            omega
          exact congrArg some hts
      · rw [if_neg hleft]
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hst, hl, -⟩
        apply hleft
        rw [hp]
        have hle : b ^ s ≤ b ^ t := Nat.pow_le_pow_right hbpos hst
        have h1 : (res + 1) * b ^ s ≤ (res + 1) * b ^ t := Nat.mul_le_mul_left _ hle
        omega

/-- (d) `stairH` 的 some 规格：`2 ≤ b`、`1 ≤ res`、`res < kk` 时，
`stairH b res kk = some s ↔ (res + 1) * b ^ s ≤ kk ∧ kk ≤ res * b ^ (s + 1)`。
纸面出处：冻结件 `stairH` 定义，`stmt.py` 的 `_stair`（唯一 `s` 的判据）。 -/
lemma stairH_eq_some_iff (b res kk s : ℕ) (hb : 2 ≤ b) (hres : 1 ≤ res)
    (hreskk : res < kk) :
    stairH b res kk = some s ↔ (res + 1) * b ^ s ≤ kk ∧ kk ≤ res * b ^ (s + 1) := by
  unfold stairH
  have h1 : res ≠ 0 := by omega
  have h2 : ¬ kk ≤ res := by omega
  rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
  have h := stairAux_spec b res kk hb hres hreskk kk 0 1 s (by simp) (by simp)
  simpa using h

/-- (d) `stairH` 的 none 规格：`2 ≤ b`、`1 ≤ res`、`res < kk` 时，
`stairH b res kk = none ↔ ¬ ∃ s, (res + 1) * b ^ s ≤ kk ∧ kk ≤ res * b ^ (s + 1)`。
纸面出处：冻结件 `stairH` 定义，`stmt.py` 的 `_stair` 返回 `None` 的情形。 -/
lemma stairH_eq_none_iff (b res kk : ℕ) (hb : 2 ≤ b) (hres : 1 ≤ res)
    (hreskk : res < kk) :
    stairH b res kk = none ↔
      ¬ ∃ s, (res + 1) * b ^ s ≤ kk ∧ kk ≤ res * b ^ (s + 1) := by
  unfold stairH
  have h1 : res ≠ 0 := by omega
  have h2 : ¬ kk ≤ res := by omega
  rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
  cases h : stairAux b res kk 0 1 kk with
  | none =>
    constructor
    · intro _ hex
      obtain ⟨s, hs⟩ := hex
      have hsome : stairAux b res kk 0 1 kk = some s :=
        (stairAux_spec b res kk hb hres hreskk kk 0 1 s (by simp) (by simp)).mpr
          ⟨Nat.zero_le s, hs.1, hs.2⟩
      rw [h] at hsome
      simp at hsome
    · intro _
      rfl
  | some t =>
    constructor
    · intro hcon
      have hconds := ((stairAux_spec b res kk hb hres hreskk kk 0 1 t
        (by simp) (by simp)).mp h).2
      exact absurd hcon (by simp)
    · intro hcon
      have hconds2 := ((stairAux_spec b res kk hb hres hreskk kk 0 1 t
        (by simp) (by simp)).mp h).2
      exact (hcon ⟨t, hconds2.1, hconds2.2⟩).elim

/-- (d) `stairH` 不等式的唯一性：满足两不等式的 `s` 至多一个。
纸面出处：冻结件 `stairH` docstring「唯一的 `s ≥ 0`」，`stmt.py` 的 `_stair`。 -/
lemma stair_cond_unique (b res kk s₁ s₂ : ℕ) (hb : 2 ≤ b) (hres : 1 ≤ res)
    (h1 : (res + 1) * b ^ s₁ ≤ kk ∧ kk ≤ res * b ^ (s₁ + 1))
    (h2 : (res + 1) * b ^ s₂ ≤ kk ∧ kk ≤ res * b ^ (s₂ + 1)) : s₁ = s₂ := by
  have hbpos : 0 < b := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle1 : res * b ^ (s₁ + 1) ≤ res * b ^ s₂ :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbpos hlt)
    have hpos : 0 < b ^ s₂ := pow_pos hbpos s₂
    have hlt2 : res * b ^ s₂ < (res + 1) * b ^ s₂ := by
      have e : (res + 1) * b ^ s₂ = res * b ^ s₂ + b ^ s₂ := by ring
      omega
    omega
  · have hle1 : res * b ^ (s₂ + 1) ≤ res * b ^ s₁ :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbpos hgt)
    have hpos : 0 < b ^ s₁ := pow_pos hbpos s₁
    have hlt2 : res * b ^ s₁ < (res + 1) * b ^ s₁ := by
      have e : (res + 1) * b ^ s₁ = res * b ^ s₁ + b ^ s₁ := by ring
      omega
    omega

/-- (d) `stairH` 的定义边case：`res = 0` 或 `kk ≤ res` 时为 `none`。
纸面出处：冻结件 `stairH` 定义首行，`stmt.py` 的 `_stair` 开头 `if res <= 0 or res >= kk`。 -/
lemma stairH_eq_none_of (b res kk : ℕ) (h : res = 0 ∨ kk ≤ res) :
    stairH b res kk = none := by
  unfold stairH
  rw [if_pos h]


/-! ### (e) `eCountH` 转为 Finset 过滤基数 -/

/-- (e) `eCountH_eq_card`：`eCountH b M R k rr` 等于过滤基数，
谓词用 `stairH_eq_some_iff` 改写为 Prop 形式（stair 不等式 ∧ ℤ 模条件）。
纸面出处：冻结件 `eCountH` 定义，`stmt.py` 的 `_E`（`ell = 0..L-2` 中满足
`res > 0`、`stair` 存在且模条件者的个数）。 -/
lemma eCountH_eq_card (b M R k rr : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    eCountH b M R k rr =
      ((Finset.range ((Nat.digits b k).length - 1)).filter (fun (ell : ℕ) =>
        let res := rr / b ^ ell
        1 ≤ res ∧ ∃ s ≤ k, (res + 1) * b ^ s ≤ k ∧ k ≤ res * b ^ (s + 1) ∧
          (if R = 0 then ((ell : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
           else ((ell : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))).card := by
  unfold eCountH
  apply list_range_filter_length_eq_card
  intro ell
  by_cases hres0 : rr / b ^ ell = 0
  · simp [hres0]
  · have hres1 : 1 ≤ rr / b ^ ell := Nat.one_le_iff_ne_zero.mpr hres0
    have hresk_of : ∀ (s : ℕ), (rr / b ^ ell + 1) * b ^ s ≤ k → rr / b ^ ell < k :=
      fun s hl => by
        have h1 : rr / b ^ ell + 1 ≤ (rr / b ^ ell + 1) * b ^ s :=
          Nat.le_mul_of_pos_right _ (pow_pos (by omega) s)
        omega
    by_cases hR : R = 0
    · subst hR
      simp only [hres0, decide_eq_true_eq, Bool.and_eq_true_iff, Bool.true_and,
        decide_eq_true_eq, reduceIte, true_and]
      by_cases hst : stairH b (rr / b ^ ell) k = none
      · rw [hst]
        simp only [Bool.false_eq_true, and_false, false_iff]
        rintro ⟨-, s, -, hl, hr, -⟩
        have hsk : stairH b (rr / b ^ ell) k = some s :=
          (stairH_eq_some_iff b (rr / b ^ ell) k s hb hres1 (hresk_of s hl)).mpr ⟨hl, hr⟩
        rw [hst] at hsk
        simp at hsk
      · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hst
        have hresk : rr / b ^ ell < k := by
          by_contra hc
          push Not at hc
          have h1 : stairH b (rr / b ^ ell) k = none :=
            stairH_eq_none_of b (rr / b ^ ell) k (Or.inr hc)
          rw [h1] at hs
          simp at hs
        obtain ⟨hl, hr⟩ := (stairH_eq_some_iff b (rr / b ^ ell) k s hb hres1 hresk).mp hs
        have hsle : s ≤ k := by
          have h1 : 2 ^ s ≤ (rr / b ^ ell + 1) * b ^ s :=
            le_trans (Nat.pow_le_pow_left hb s) (Nat.le_mul_of_pos_left _ (by omega))
          have h2 : s < 2 ^ s := Nat.lt_two_pow_self
          omega
        rw [hs]
        dsimp only
        constructor
        · intro h
          exact ⟨hres1, s, hsle, hl, hr, of_decide_eq_true h.2⟩
        · rintro ⟨-, t, -, hlt, hrt, hmod⟩
          have hsk : stairH b (rr / b ^ ell) k = some t :=
            (stairH_eq_some_iff b (rr / b ^ ell) k t hb hres1 (hresk_of t hlt)).mpr ⟨hlt, hrt⟩
          rw [hs] at hsk
          have hts : s = t := Option.some.inj hsk
          subst hts
          exact ⟨hres0, decide_eq_true hmod⟩
    · simp only [hres0, decide_eq_true_eq, Bool.and_eq_true_iff, Bool.true_and,
        decide_eq_true_eq, hR, ↓reduceIte]
      by_cases hst : stairH b (rr / b ^ ell) k = none
      · rw [hst]
        simp only [Bool.false_eq_true, and_false, false_iff]
        rintro ⟨-, s, -, hl, hr, -⟩
        have hsk : stairH b (rr / b ^ ell) k = some s :=
          (stairH_eq_some_iff b (rr / b ^ ell) k s hb hres1 (hresk_of s hl)).mpr ⟨hl, hr⟩
        rw [hst] at hsk
        simp at hsk
      · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hst
        have hresk : rr / b ^ ell < k := by
          by_contra hc
          push Not at hc
          have h1 : stairH b (rr / b ^ ell) k = none :=
            stairH_eq_none_of b (rr / b ^ ell) k (Or.inr hc)
          rw [h1] at hs
          simp at hs
        obtain ⟨hl, hr⟩ := (stairH_eq_some_iff b (rr / b ^ ell) k s hb hres1 hresk).mp hs
        have hsle : s ≤ k := by
          have h1 : 2 ^ s ≤ (rr / b ^ ell + 1) * b ^ s :=
            le_trans (Nat.pow_le_pow_left hb s) (Nat.le_mul_of_pos_left _ (by omega))
          have h2 : s < 2 ^ s := Nat.lt_two_pow_self
          omega
        rw [hs]
        dsimp only
        constructor
        · intro h
          exact ⟨hres1, s, hsle, hl, hr, of_decide_eq_true h.2⟩
        · rintro ⟨-, t, -, hlt, hrt, hmod⟩
          have hsk : stairH b (rr / b ^ ell) k = some t :=
            (stairH_eq_some_iff b (rr / b ^ ell) k t hb hres1 (hresk_of t hlt)).mpr ⟨hlt, hrt⟩
          rw [hs] at hsk
          have hts : s = t := Option.some.inj hsk
          subst hts
          exact ⟨hres0, decide_eq_true hmod⟩

/-! ### (f) `epsH` 与 `scH` 链和 -/

lemma epsH_apply (b M k j r i : ℕ) :
    epsH b M k j r i =
      (if (decide (0 < r / b ^ (j - i)) && decide (r / b ^ (j - i) < k * b ^ (i - 1)) &&
          ((match stairH b (r / b ^ (j - i)) (k * b ^ (i - 1)) with
            | some s => decide (s % M ≠ M - 1)
            | none => false) || decide (r / b ^ (j - i) = k / b))) then 1 else 0) := rfl

/-- (f) `epsH` 的 Prop 刻画（R = 0 链项）：`epsH b M k j r i = 1` 当且仅当
`0 < ri`、`ri < m0` 且（`stairH b ri m0` 存在且 `s % M ≠ M - 1`，或 `ri = k / b`）；
取值为 0 的充要条件为该 Prop 的否定。
纸面出处：冻结件 `epsH` 定义，`stmt.py` 的 `sc_stmt` 内层循环中 eps_i 的判据。 -/
lemma epsH_eq_one_iff (b M k j r i : ℕ) (hb : 2 ≤ b) :
    epsH b M k j r i = 1 ↔
      0 < r / b ^ (j - i) ∧ r / b ^ (j - i) < k * b ^ (i - 1) ∧
        ((∃ s, (r / b ^ (j - i) + 1) * b ^ s ≤ k * b ^ (i - 1) ∧
            k * b ^ (i - 1) ≤ (r / b ^ (j - i)) * b ^ (s + 1) ∧ s % M ≠ M - 1) ∨
          r / b ^ (j - i) = k / b) := by
  rw [epsH_apply]
  by_cases hst : stairH b (r / b ^ (j - i)) (k * b ^ (i - 1)) = none
  · rw [hst]
    dsimp only
    by_cases hc : (decide (0 < r / b ^ (j - i)) &&
        decide (r / b ^ (j - i) < k * b ^ (i - 1)) &&
        (false || decide (r / b ^ (j - i) = k / b))) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true_iff, Bool.false_or, decide_eq_true_eq] at hc
      simp only [eq_self_iff_true, true_iff]
      exact ⟨hc.1.1, hc.1.2, Or.inr hc.2⟩
    · rw [if_neg hc]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2, h3⟩
      rcases h3 with ⟨s, hl, hr, -⟩ | hf
      · exfalso
        have hsk : stairH b (r / b ^ (j - i)) (k * b ^ (i - 1)) = some s :=
          (stairH_eq_some_iff b (r / b ^ (j - i)) (k * b ^ (i - 1)) s hb h1 h2).mpr ⟨hl, hr⟩
        rw [hst] at hsk
        simp at hsk
      · apply hc
        simp only [Bool.and_eq_true_iff, Bool.false_or, decide_eq_true_eq]
        exact ⟨⟨h1, h2⟩, hf⟩
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hst
    rw [hs]
    dsimp only
    by_cases hc : (decide (0 < r / b ^ (j - i)) &&
        decide (r / b ^ (j - i) < k * b ^ (i - 1)) &&
        (decide (s % M ≠ M - 1) || decide (r / b ^ (j - i) = k / b))) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hl, hr⟩ := (stairH_eq_some_iff b (r / b ^ (j - i)) (k * b ^ (i - 1)) s hb
        hc.1.1 hc.1.2).mp hs
      simp only [eq_self_iff_true, true_iff]
      refine ⟨hc.1.1, hc.1.2, ?_⟩
      rcases hc.2 with hmod | hf
      · exact Or.inl ⟨s, hl, hr, hmod⟩
      · exact Or.inr hf
    · rw [if_neg hc]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2, h3⟩
      apply hc
      simp only [Bool.and_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨h1, h2⟩, ?_⟩
      rcases h3 with ⟨t, hl, hr, htmod⟩ | hf
      · have hsk : stairH b (r / b ^ (j - i)) (k * b ^ (i - 1)) = some t :=
          (stairH_eq_some_iff b (r / b ^ (j - i)) (k * b ^ (i - 1)) t hb h1 h2).mpr ⟨hl, hr⟩
        rw [hs] at hsk
        have hts : t = s := Option.some.inj hsk.symm
        subst hts
        exact Or.inl htmod
      · exact Or.inr hf

/-- (f) `epsH` 取 0 的刻画：`epsH b M k j r i = 0 ↔ ¬ (epsH = 1 的 Prop)`。
纸面出处：冻结件 `epsH` 定义（if-else 两支），`stmt.py` 的 `sc_stmt` 内层循环。 -/
lemma epsH_eq_zero_iff (b M k j r i : ℕ) (hb : 2 ≤ b) :
    epsH b M k j r i = 0 ↔
      ¬ (0 < r / b ^ (j - i) ∧ r / b ^ (j - i) < k * b ^ (i - 1) ∧
        ((∃ s, (r / b ^ (j - i) + 1) * b ^ s ≤ k * b ^ (i - 1) ∧
            k * b ^ (i - 1) ≤ (r / b ^ (j - i)) * b ^ (s + 1) ∧ s % M ≠ M - 1) ∨
          r / b ^ (j - i) = k / b)) := by
  have h01 : epsH b M k j r i = 0 ∨ epsH b M k j r i = 1 := by
    rw [epsH_apply]
    split_ifs with hc
    · exact Or.inr rfl
    · exact Or.inl rfl
  constructor
  · intro h0 h1prop
    have h1eq : epsH b M k j r i = 1 := (epsH_eq_one_iff b M k j r i hb).mpr h1prop
    rw [h0] at h1eq
    exact absurd h1eq (by norm_num)
  · intro hnot
    rcases h01 with h | h
    · exact h
    · exfalso
      exact hnot ((epsH_eq_one_iff b M k j r i hb).mp h)

/-- (f) `scH` 中 foldl 链和等于 `Finset.range` 求和：
`(List.range j).foldl (fun acc t => acc + epsH b M k j r (t + 1)) 0
 = ∑ t ∈ Finset.range j, epsH b M k j r (t + 1)`。
纸面出处：冻结件 `scH` 定义中 `chain` 的 foldl，`stmt.py` 的 `sc_stmt` 中 `Σ_{i=1..j} eps_i`。 -/
lemma scH_chain_eq_sum_aux (b M k r : ℕ) :
    ∀ (j q : ℕ), (List.range j).foldl (fun acc t => acc + epsH b M k q r (t + 1)) 0 =
      ∑ t ∈ Finset.range j, epsH b M k q r (t + 1) := by
  intro j
  induction j with
  | zero => intro q; simp
  | succ j ih =>
    intro q
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih q, Finset.sum_range_succ]

/-- (f) `scH_chain_eq_sum`：`scH_chain_eq_sum_aux` 在 `q = j` 处的特例，即
冻结件 `scH` 中 `chain` 的 foldl 链和。
纸面出处：冻结件 `scH` 定义的 `chain` 分支，`stmt.py` 的 `sc_stmt` 链项求和。 -/
lemma scH_chain_eq_sum (b M k j r : ℕ) :
    (List.range j).foldl (fun acc t => acc + epsH b M k j r (t + 1)) 0 =
      ∑ t ∈ Finset.range j, epsH b M k j r (t + 1) :=
  scH_chain_eq_sum_aux b M k r j j

/-- (f) `scH` 的展开：R = 0 时 `scH = baseH + j + ∑ t ∈ Finset.range j, epsH .. (t+1)`；
R ≠ 0 时 `scH = baseH + j`。
纸面出处：冻结件 `scH` 定义，`stmt.py` 的 `sc_stmt`（R ≠ 0 与 R = 0 两支）。 -/
lemma scH_unfold (b M R k j r : ℕ) :
    scH b M R k j r =
      baseH b M R k (r / b ^ j) + j +
        (if R = 0 then ∑ t ∈ Finset.range j, epsH b M k j r (t + 1) else 0) := by
  unfold scH
  by_cases hR : R = 0
  · simp only [hR, ↓reduceIte]
    rw [scH_chain_eq_sum]
  · simp only [hR, ↓reduceIte]

/-! ### (g) `baseH` 减法不截断 -/

/-- (g) `baseH` 的 L = 1 支减法不截断：在定理假设下
`M * (K0 + 1) + 2 ≥ (if a0 = 0 then 1 else 0) + (if B = 2 ∧ 2 * a0 = k then 1 else 0)`，
`baseH` 在该支可写成 ℤ 中的显式差。
纸面出处：冻结件 `baseH` 的 L = 1 支，`stmt.py` 的 `base_j0` 的 L == 1 支。 -/
lemma baseH_L1_int (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k)
    (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hL : (Nat.digits b k).length = 1) :
    (baseH b M R k a0 : ℤ) =
      (M : ℤ) * ((k / bPart b k : ℕ) + 1) + 2 -
        (if a0 = 0 then (1 : ℤ) else 0) -
        (if bPart b k = 2 ∧ 2 * a0 = k then (1 : ℤ) else 0) := by
  obtain ⟨-, -, -, hK0, -⟩ := bPart_basic b k hb hk hbk hgcd hB
  unfold baseH
  simp only [hL, ↓reduceIte]
  have hge : (if a0 = 0 then (1 : ℕ) else 0) +
      (if bPart b k = 2 ∧ 2 * a0 = k then (1 : ℕ) else 0) ≤
      M * (k / bPart b k + 1) + 2 := by
    have h1 : M * (k / bPart b k + 1) ≥ 2 * 2 := by
      have h2 : (2 : ℕ) ≤ k / bPart b k + 1 := by omega
      exact Nat.mul_le_mul hM h2
    split_ifs <;> omega
  have hle1 : (if a0 = 0 then (1 : ℕ) else 0) ≤ M * (k / bPart b k + 1) + 2 := by
    split_ifs <;> omega
  have hle2 : (if bPart b k = 2 ∧ 2 * a0 = k then (1 : ℕ) else 0) ≤
      M * (k / bPart b k + 1) + 2 - (if a0 = 0 then (1 : ℕ) else 0) := by
    split_ifs <;> omega
  rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
  split_ifs <;> push_cast <;> ring

/-- (g) `baseH` 的 L ≥ 2 支减法不截断：R = 0 时无减法；R ≠ 0 时
`val ≥ M * (K0 + 1) ≥ 4 ≥ 1`，指示项被减数足够大，
`baseH` 可写成 ℤ 中的显式差。
纸面出处：冻结件 `baseH` 的 L ≥ 2 支，`stmt.py` 的 `base_j0` 的 L ≥ 2 支与 Spec 指示项。 -/
lemma baseH_Lge2_int (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k)
    (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hL : (Nat.digits b k).length ≠ 1) :
    (baseH b M R k a0 : ℤ) =
      (if R = 0 then
        ((M : ℤ) * ((k / bPart b k : ℕ) + 1) + ((Nat.digits b k).length : ℤ) +
          (eCountH b M R k a0 : ℤ))
       else
        ((M : ℤ) * ((k / bPart b k : ℕ) + 1) + ((Nat.digits b k).length : ℤ) +
          (eCountH b M R k a0 : ℤ)) -
          (if (decide (a0 = k / b) ||
              (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
                decide (a0 = k / b + k / bPart b k)) ||
              decide (1 ≤ eCountH b M R k a0)) then (1 : ℤ) else 0)) := by
  obtain ⟨-, -, -, hK0, -⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hL2 : 2 ≤ (Nat.digits b k).length := by
    have hpos : 0 < (Nat.digits b k).length := by
      rw [Nat.length_digits b k (by omega) hk.ne']
      omega
    omega
  unfold baseH
  simp only [hL, ↓reduceIte]
  by_cases hR : R = 0
  · simp only [hR, ↓reduceIte]
    push_cast
    ring
  · simp only [hR, ↓reduceIte]
    have hge : (if (decide (a0 = k / b) ||
        (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
          decide (a0 = k / b + k / bPart b k)) ||
        decide (1 ≤ eCountH b M R k a0)) then (1 : ℕ) else 0) ≤
        M * (k / bPart b k + 1) + (Nat.digits b k).length + eCountH b M R k a0 := by
      have h1 : 4 ≤ M * (k / bPart b k + 1) := by
        have h2 : (2 : ℕ) ≤ k / bPart b k + 1 := by omega
        have h3 : (2 : ℕ) * 2 ≤ M * (k / bPart b k + 1) := Nat.mul_le_mul hM h2
        omega
      split_ifs <;> omega
    rw [Nat.cast_sub hge]
    split_ifs <;> push_cast <;> ring


end EJC28P12
