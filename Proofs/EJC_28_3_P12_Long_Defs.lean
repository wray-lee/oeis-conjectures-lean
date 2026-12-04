import Proofs.EJC_28_3_P12_General
import Proofs.EJC_28_3_P12_Long_M2

/-!
# EJC 28(3) P3.12：长文 B 的 M3 / M5 共用定义

从 `EJC_28_3_P12_Long.lean` 原样移出（定义文本未改），使证明文件可先于陈述文件编译。
-/

namespace EJC28P12

/-! ### M3 / M5 共用的辅助定义 -/

/-- 纸面稿的 $J_Q(c_0)$：$J_Q(0)=\{1\}$，其余为 $\{c_0,c_0+1\}\cap[1,Q-1]$。 -/
def J (Q c0 : ℕ) : Finset ℕ :=
  if c0 = 0 then {1} else {c0, c0 + 1} ∩ Finset.Icc 1 (Q - 1)

/-- 纸面稿的 $D_Q(k,c_0)=\{\lfloor jk/Q\rfloor:j\in J_Q(c_0)\}$；M3 取 $Q=q$。 -/
def D (Q k c0 : ℕ) : Finset ℕ :=
  (J Q c0).image (fun j => j * k / Q)

/-- M3 的低档集 $\mathcal L_q(k,c)$：$q=2$ 时为 $D_q$ 的全部 $\alpha k+\beta$ 提升，$q\ge3$ 时为 $c_1k+D_q$。 -/
def lowM3 (q k c : ℕ) : Finset ℕ :=
  if q = 2 then (Finset.range (k * q)).filter (fun r => r % k ∈ D q k (c % q))
  else (D q k (c % q)).image (fun β => (c / q) * k + β)

/-- M5 的低档集：$q^s=2$ 时为 $D_Q$ 的全部 $\alpha k+\beta$ 提升，其余为 $c_1k+D_Q$，$Q=q^{p-s}$。 -/
def lowM5 (q p s k c : ℕ) : Finset ℕ :=
  if q ^ s = 2 then
    (Finset.range (k * q ^ s)).filter (fun r => r % k ∈ D (q ^ (p - s)) k (c % (q ^ (p - s))))
  else (D (q ^ (p - s)) k (c % (q ^ (p - s)))).image
    (fun β => (c / (q ^ (p - s))) * k + β)

end EJC28P12
