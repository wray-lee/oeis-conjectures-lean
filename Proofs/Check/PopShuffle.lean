import Proofs.ShCount

/-! Axiom audit for the package on pop shuffle queues. -/

#check @ShQ.wilf_pop_equivalent
#check @ShQ.card_rec
#check @ShQ.card_init
#print axioms ShQ.wilf_pop_equivalent
#print axioms ShQ.card_rec
#print axioms ShQ.card_init
#print axioms ShQ.no_agree
#print axioms ShQ.sortSet_eq
#print axioms ShQ.sortSet_finite

open ShQ in
/-- The input `2 1` is sorted by push, push, shuffle, pop. -/
example : Sortable inShuffle [2, 1] :=
  .head (.push 2 [1] [] [] false) <| .head (.push 1 [] [2] [] false) <|
    .head (.shuffle [] [2, 1] [] (by decide)) <| .single (.pop [] [1, 2] [] true (by decide))
