import Proofs.ZSF_Main

/-! Axiom check for `ZSFlow.mainTheorems`. Build serially with
`lake build Proofs.Check.ZSFlow`.
The completed construction depends only on the standard three axioms
(`propext`, `Classical.choice`, `Quot.sound`): no `sorryAx`. -/

#print axioms ZSFlow.mainTheorems
