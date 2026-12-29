import Proofs.TrMain

/-!
# Axiom Audit for `TriCommGraph`

Verifies that every main theorem depends only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms TriCommGraph.card_projLine_le_indepNum
#print axioms TriCommGraph.isPrincipalIdealRing_tfae
#print axioms TriCommGraph.upperTriSubring_isPrincipalIdealRing_tfae
#print axioms TriCommGraph.dedekindPsi_rat_eq
#print axioms TriCommGraph.indepNum_commGraph_tri2_zmod
#print axioms TriCommGraph.cliqueCoverNum_commGraph_tri2_zmod
#print axioms TriCommGraph.upperTriSubring_zmod_indepNum_and_cliqueCoverNum
#print axioms TriCommGraph.upperTriSubring_zmod_lt_guess
#print axioms TriCommGraph.upperTriSubring_zmod_prime_pow_lt_cor29
#print axioms TriCommGraph.R8.not_isPrincipalIdealRing
#print axioms TriCommGraph.R8.card_projLine
#print axioms TriCommGraph.R8.indepNum_and_cliqueCoverNum
#print axioms TriCommGraph.upperTriSubring_r8_indepNum_and_cliqueCoverNum
