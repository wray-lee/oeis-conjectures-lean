import Proofs.Conj5W_Edges
namespace Leaper
open Finset
variable {d r : ℕ}
abbrev w5Graph (d r : ℕ) := piGraph (4*d+r) (5*d+r) (w5N d r)

def w5RepE (r : ℕ) (W : w5Word d) (E : w5Edges d r) : Prop :=
  E ⊆ (w5Graph d r).edgeFinset ∧
  ∀ u < 9*d+2*r, ∀ i s, w5Use (d:=d) (r:=r) E u i s ↔ w5Selected r W u i s

def w5I (d r : ℕ) (E : w5Edges d r) : Prop := ∀ x < d, ∀ i < 5,
  w5Deg (d:=d) (r:=r) E (x+(6*d+r)) i = 1

def w5Two (d r : ℕ) (E : w5Edges d r) : Prop := E ⊆ (w5Graph d r).edgeFinset ∧
  ∀ v : Fin (w5N d r), (E.filter fun e => v ∈ e).card = 2

def w5Mono (d r : ℕ) (E : w5Edges d r) : Prop := ∀ f : Fin (w5N d r) → Bool,
  (∀ v w, s(v,w) ∈ E → f v = f w) → ∀ v w, f v = f w
#print axioms w5_sources
#print axioms w5_degree
#print axioms w5_layer
end Leaper
