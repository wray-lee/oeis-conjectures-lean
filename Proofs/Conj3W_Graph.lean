import Proofs.Conj3W_Edges

/-!
# r94 α=3 组 G 的共享定义

照抄 `.scratch/r93-a3/arch/plan.txt:117-126`。G 的各模块都从这里取定义，不再另立。
-/

namespace Leaper
open Finset

abbrev w3Graph (d r : ℕ) := piGraph (2*d+r) (3*d+r) (w3N d r)

/-- 边集 `E` 恰好实现词 `W` 选中的边。 -/
def w3Rep {d : ℕ} (r : ℕ) (W : w3Word d) (E : w3Edges d r) : Prop :=
  E ⊆ (w3Graph d r).edgeFinset ∧
  ∀ u < 5*d+2*r, ∀ i s, w3Use (d:=d) (r:=r) E u i s ↔ w3Selected r W u i s

/-- 每个切口列（源列 `x+b`）三层各出一条边，即无 ghost。 -/
def w3I (d r : ℕ) (E : w3Edges d r) : Prop := ∀ x < d, ∀ i < 3,
  w3Deg (d:=d) (r:=r) E (x+(3*d+r)) i = 1

/-- 2-factor：`E` 是原图边，每点恰在两条边上。 -/
def w3Two (d r : ℕ) (E : w3Edges d r) : Prop := E ⊆ (w3Graph d r).edgeFinset ∧
  ∀ v : Fin (w3N d r), (E.filter fun e => v ∈ e).card = 2

/-- 连通：沿 `E` 的边不变的着色只有常值。 -/
def w3Mono (d r : ℕ) (E : w3Edges d r) : Prop := ∀ f : Fin (w3N d r) → Bool,
  (∀ v w, s(v,w) ∈ E → f v = f w) → ∀ v w, f v = f w

end Leaper
