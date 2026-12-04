import Proofs.EJC_28_3_P12_General
import Proofs.EJC_28_3_P12_Long_M2
import Proofs.EJC_28_3_P12_Long_Defs
import Proofs.EJC_28_3_P12_Long_M5g

/-!
# EJC 28(3) P3.12：长文 B 的陈述骨架

本文件固定 M2、M3、M5 及其降阶形式的 Lean 陈述；证明在 `Long_M2`、`Long_M5a`–`Long_M5g`。
定义沿用 `EJC_28_3_P12`、`EJC_28_3_P12_Main`、`EJC_28_3_P12_General`；
`J`、`D`、`lowM3`、`lowM5` 原样移至 `EJC_28_3_P12_Long_Defs`。
-/

namespace EJC28P12

/-! ### 定理 M2 -/

/-- 对应 `M2-proof.md` §1「定理 M2」：乘底时余数必须同步取 $r'=br+d_0$。 -/
theorem M2 (b c M R m r d0 : ℕ)
    (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (L b c M R (m * b) (b * r + d0)) = sc (L b c M R m r) + 1 :=
  sc_mul_base b c M R m r d0 hb hc0 hcb hM hR hm hr hd0

/-! ### 定理 M3 -/

/-- 对应 `M3-proof.md` §1.1「定理 M3」：$b=q^2$、$m=kq$、$\gcd(k,q)=1$。 -/
theorem M3 (q c M R k r : ℕ)
    (hq : 2 ≤ q) (hc0 : 0 < c) (hcb : c < q ^ 2) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q) :
    sc (L (q ^ 2) c M R (k * q) r) =
      M * (k + (D q k (c % q)).card) +
        (if r ∈ lowM3 q k c then 0 else 1) :=
  M3_main q c M R k r hq hc0 hcb hM hR hk hkq hr

/-! ### 定理 M5 与降阶 -/

/-- 对应 `M5-proof.md` §1.1「定理 M5」：$b=q^p$、$1\le s<p$ 的闭式。 -/
theorem M5 (q p s c M R k r : ℕ)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (hs0 : 1 ≤ s) (hsp : s < p)
    (hc0 : 0 < c) (hcb : c < q ^ p) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q ^ s) :
    sc (L (q ^ p) c M R (k * q ^ s) r) =
      M * (k + (D (q ^ (p - s)) k (c % (q ^ (p - s)))).card) +
        (if r ∈ lowM5 q p s k c then 0 else 1) :=
  M5_main q p s c M R k r hq hp hs0 hsp hc0 hcb hM hR hk hkq hr

/-- 对应 `M5-proof.md` §5「定理 5.1」：$v\ge0$ 时按 $t=\lfloor v/p\rfloor$ 降阶。 -/
theorem M5_reduce (q p v c M R k r : ℕ)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (hc0 : 0 < c) (hcb : c < q ^ p)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hkq : Nat.Coprime k q)
    (hr : r < k * q ^ v) :
    r / ((q ^ p) ^ (v / p)) < k * q ^ (v % p) ∧
      sc (L (q ^ p) c M R (k * q ^ v) r) =
        sc (L (q ^ p) c M R (k * q ^ (v % p))
          (r / ((q ^ p) ^ (v / p)))) + v / p :=
  m5_reduce_aux q p v c M R k r hq hp hc0 hcb hM hR hk hr

end EJC28P12
