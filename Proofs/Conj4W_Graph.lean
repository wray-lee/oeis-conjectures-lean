import Proofs.Conj4W_Edges

/-!
# α=4 组 G 的共享定义

照抄 `Conj3W_Graph.lean`，参数换成 a=3d+r、b=4d+r、H=7d+2r、n=8b-d，
切口列是 `x+d`（计划 §3：两步前移）。注意 `Conj4W_Local.w4Rep` 是端口重编号，
故这里的边集实现谓词命名 `w4RepE`。
-/

namespace Leaper
open Finset

variable {d r : ℕ}

abbrev w4Graph (d r : ℕ) := piGraph (3*d+r) (4*d+r) (w4N d r)

/-- 边集 `E` 恰好实现词 `W` 选中的边。 -/
def w4RepE (r : ℕ) (W : w4Word d) (E : w4Edges d r) : Prop :=
  E ⊆ (w4Graph d r).edgeFinset ∧
  ∀ u < 7*d+2*r, ∀ i s, w4Use (d:=d) (r:=r) E u i s ↔ w4Selected r W u i s

/-- 每个切口列（源列 `x+d`）五层各出一条边，即无 ghost。 -/
def w4I (d r : ℕ) (E : w4Edges d r) : Prop := ∀ x < d, ∀ i < 5,
  w4Deg (d:=d) (r:=r) E (x+d) i = 1

/-- 2-factor：`E` 是原图边，每点恰在两条边上。 -/
def w4Two (d r : ℕ) (E : w4Edges d r) : Prop := E ⊆ (w4Graph d r).edgeFinset ∧
  ∀ v : Fin (w4N d r), (E.filter fun e => v ∈ e).card = 2

/-- 连通：沿 `E` 的边不变的着色只有常值。 -/
def w4Mono (d r : ℕ) (E : w4Edges d r) : Prop := ∀ f : Fin (w4N d r) → Bool,
  (∀ v w, s(v,w) ∈ E → f v = f w) → ∀ v w, f v = f w

#print axioms w4_sources
#print axioms w4_degree
#print axioms w4_layer
end Leaper
