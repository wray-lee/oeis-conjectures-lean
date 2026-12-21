import Proofs.FindStat494_Eval

/-!
Concrete kernel-verified checkpoints for `stateAfter 12`, the 6 collapsed
polynomials `P0..P5`, and the pre-collapsed linear combinations `Q_V*`
used across the 10 Fin 6 interleavings.
-/

namespace FindStat494

def S6Lit : List StateTermN :=
[
  ((false, false, false), (0, 2, 3), 13), ((false, false, false), (0, 3, 2), 18), ((false, false, true), (1, 2, 2), 23),
  ((false, false, true), (2, 2, 1), 8), ((false, false, true), (2, 3, 1), 5), ((false, false, true), (3, 0, 0), 28),
  ((false, false, true), (3, 2, 0), 18), ((false, false, true), (3, 3, 0), 19), ((false, true, false), (0, 3, 0), 3),
  ((false, true, false), (0, 3, 2), 13), ((false, true, false), (0, 3, 3), 12), ((false, true, false), (1, 2, 0), 22),
  ((false, true, false), (1, 2, 3), 26), ((false, true, false), (2, 1, 0), 9), ((false, true, false), (2, 1, 2), 8),
  ((false, true, false), (2, 1, 3), 5), ((false, true, false), (2, 2, 1), 23), ((false, true, false), (2, 3, 1), 26),
  ((false, true, false), (3, 0, 2), 18), ((false, true, false), (3, 0, 3), 19), ((false, true, false), (3, 2, 0), 13),
  ((false, true, false), (3, 3, 0), 12), ((false, true, true), (0, 2, 3), 18), ((false, true, true), (0, 3, 0), 3),
  ((false, true, true), (0, 3, 2), 13), ((false, true, true), (1, 2, 0), 22), ((false, true, true), (2, 1, 0), 9),
  ((false, true, true), (3, 0, 0), 28), ((true, false, false), (0, 0, 3), 28), ((true, false, false), (0, 2, 3), 18),
  ((true, false, false), (0, 3, 3), 19), ((true, false, false), (1, 0, 2), 9), ((true, false, false), (1, 3, 2), 5),
  ((true, false, false), (2, 0, 1), 22), ((true, false, true), (0, 2, 3), 13), ((true, false, true), (0, 3, 2), 18),
  ((true, true, false), (0, 0, 3), 3), ((true, true, false), (0, 3, 0), 28), ((true, true, false), (1, 0, 3), 13),
  ((true, true, false), (1, 1, 3), 5), ((true, true, false), (1, 3, 0), 18), ((true, true, false), (1, 3, 1), 26),
  ((true, true, false), (2, 0, 1), 22), ((true, true, false), (2, 0, 2), 27), ((true, true, false), (2, 1, 0), 9),
  ((true, true, false), (2, 1, 2), 8), ((true, true, false), (2, 2, 0), 4), ((true, true, false), (2, 2, 1), 23),
  ((true, true, true), (0, 3, 0), 28), ((true, true, true), (1, 0, 4), 9), ((true, true, true), (1, 1, 3), 26),
  ((true, true, true), (1, 3, 0), 18), ((true, true, true), (1, 3, 1), 26), ((true, true, true), (2, 0, 4), 22),
  ((true, true, true), (2, 1, 0), 9), ((true, true, true), (2, 1, 3), 5), ((true, true, true), (2, 2, 0), 4),
  ((true, true, true), (2, 2, 1), 23), ((true, true, true), (2, 2, 2), 8)
]

def S9Lit : List StateTermN :=
[
  ((false, false, false), (0, 2, 4), 3), ((false, false, false), (0, 3, 4), 25), ((false, false, false), (0, 4, 2), 28),
  ((false, false, false), (0, 4, 3), 6), ((false, false, false), (1, 0, 5), 26), ((false, false, false), (1, 3, 4), 12),
  ((false, false, false), (1, 4, 3), 19), ((false, false, false), (2, 0, 4), 28), ((false, false, false), (3, 0, 3), 4),
  ((false, false, false), (4, 0, 2), 28), ((false, false, true), (0, 1, 5), 26), ((false, false, true), (0, 2, 4), 28),
  ((false, false, true), (0, 3, 3), 4), ((false, false, true), (0, 4, 2), 28), ((false, false, true), (2, 3, 3), 7),
  ((false, false, true), (3, 3, 2), 24), ((false, false, true), (3, 4, 2), 19), ((false, false, true), (4, 1, 1), 6),
  ((false, false, true), (4, 3, 1), 19), ((false, false, true), (4, 4, 1), 6), ((false, false, true), (5, 1, 0), 5),
  ((false, false, true), (5, 3, 0), 21), ((false, false, true), (5, 4, 0), 5), ((false, true, false), (0, 3, 3), 27),
  ((false, true, false), (0, 3, 4), 6), ((false, true, false), (0, 3, 5), 10), ((false, true, false), (0, 4, 2), 6),
  ((false, true, false), (0, 4, 3), 25), ((false, true, false), (0, 4, 5), 26), ((false, true, false), (1, 0, 5), 5),
  ((false, true, false), (1, 4, 1), 25), ((false, true, false), (1, 4, 3), 12), ((false, true, false), (1, 4, 4), 25),
  ((false, true, false), (1, 5, 0), 26), ((false, true, false), (2, 0, 4), 3), ((false, true, false), (2, 3, 1), 12),
  ((false, true, false), (2, 3, 4), 12), ((false, true, false), (2, 4, 0), 28), ((false, true, false), (3, 0, 4), 25),
  ((false, true, false), (3, 0, 5), 21), ((false, true, false), (3, 2, 1), 19), ((false, true, false), (3, 2, 3), 24),
  ((false, true, false), (3, 2, 4), 19), ((false, true, false), (3, 3, 2), 7), ((false, true, false), (3, 4, 0), 6),
  ((false, true, false), (3, 4, 2), 12), ((false, true, false), (3, 5, 0), 10), ((false, true, false), (4, 0, 2), 28),
  ((false, true, false), (4, 0, 3), 6), ((false, true, false), (4, 0, 5), 5), ((false, true, false), (4, 1, 3), 19),
  ((false, true, false), (4, 1, 4), 6), ((false, true, false), (4, 2, 0), 3), ((false, true, false), (4, 3, 0), 25),
  ((false, true, false), (4, 3, 1), 12), ((false, true, false), (4, 4, 1), 25), ((false, true, false), (4, 5, 0), 26),
  ((false, true, true), (0, 1, 5), 5), ((false, true, true), (0, 3, 0), 25), ((false, true, true), (0, 3, 3), 27),
  ((false, true, true), (0, 3, 4), 6), ((false, true, true), (0, 4, 0), 18), ((false, true, true), (0, 4, 2), 6),
  ((false, true, true), (0, 4, 3), 25), ((false, true, true), (1, 3, 4), 19), ((false, true, true), (1, 4, 0), 3),
  ((false, true, true), (1, 4, 1), 25), ((false, true, true), (1, 4, 3), 12), ((false, true, true), (2, 3, 0), 25),
  ((false, true, true), (2, 3, 1), 12), ((false, true, true), (3, 0, 0), 6), ((false, true, true), (3, 2, 0), 6),
  ((false, true, true), (3, 2, 1), 19), ((false, true, true), (4, 0, 0), 13), ((false, true, true), (4, 1, 0), 28),
  ((false, true, true), (4, 1, 1), 6), ((true, false, false), (0, 2, 4), 28), ((true, false, false), (0, 3, 3), 4),
  ((true, false, false), (0, 3, 5), 21), ((true, false, false), (0, 4, 2), 28), ((true, false, false), (0, 4, 5), 5),
  ((true, false, false), (1, 1, 4), 6), ((true, false, false), (1, 3, 4), 19), ((true, false, false), (1, 4, 4), 6),
  ((true, false, false), (2, 1, 3), 19), ((true, false, false), (2, 4, 3), 19), ((true, false, false), (3, 1, 2), 12),
  ((true, false, true), (0, 2, 4), 3), ((true, false, true), (0, 3, 4), 25), ((true, false, true), (0, 4, 2), 28),
  ((true, false, true), (0, 4, 3), 6), ((true, false, true), (1, 0, 5), 26), ((true, false, true), (1, 3, 4), 12),
  ((true, false, true), (1, 4, 3), 19), ((true, false, true), (2, 0, 4), 28), ((true, false, true), (3, 0, 3), 4),
  ((true, false, true), (4, 0, 2), 28), ((true, true, false), (1, 1, 4), 25), ((true, true, false), (1, 4, 1), 6),
  ((true, true, false), (1, 5, 0), 5), ((true, true, false), (2, 0, 4), 3), ((true, true, false), (2, 0, 5), 15),
  ((true, true, false), (2, 1, 4), 18), ((true, true, false), (2, 2, 4), 13), ((true, true, false), (2, 4, 1), 13),
  ((true, true, false), (2, 4, 2), 18), ((true, true, false), (2, 5, 0), 16), ((true, true, false), (3, 0, 3), 27),
  ((true, true, false), (3, 0, 5), 21), ((true, true, false), (3, 1, 2), 12), ((true, true, false), (3, 1, 3), 7),
  ((true, true, false), (3, 2, 1), 19), ((true, true, false), (3, 2, 3), 24), ((true, true, false), (3, 3, 1), 24),
  ((true, true, false), (3, 3, 2), 7), ((true, true, false), (3, 5, 0), 10), ((true, true, false), (4, 0, 3), 6),
  ((true, true, false), (4, 0, 4), 28), ((true, true, false), (4, 2, 0), 3), ((true, true, false), (4, 3, 0), 25),
  ((true, true, false), (4, 4, 0), 3), ((true, true, true), (0, 3, 0), 6), ((true, true, true), (0, 4, 0), 13),
  ((true, true, true), (1, 0, 5), 5), ((true, true, true), (1, 4, 0), 28), ((true, true, true), (1, 4, 1), 6),
  ((true, true, true), (2, 0, 5), 16), ((true, true, true), (2, 1, 0), 13), ((true, true, true), (2, 1, 5), 30),
  ((true, true, true), (2, 2, 4), 18), ((true, true, true), (2, 4, 0), 6), ((true, true, true), (2, 4, 1), 13),
  ((true, true, true), (2, 4, 2), 18), ((true, true, true), (3, 0, 0), 6), ((true, true, true), (3, 0, 3), 4),
  ((true, true, true), (3, 0, 4), 25), ((true, true, true), (3, 1, 0), 10), ((true, true, true), (3, 1, 5), 11),
  ((true, true, true), (3, 2, 0), 6), ((true, true, true), (3, 2, 1), 19), ((true, true, true), (3, 2, 4), 19),
  ((true, true, true), (3, 3, 0), 23), ((true, true, true), (3, 3, 1), 24), ((true, true, true), (3, 3, 2), 7),
  ((true, true, true), (3, 3, 3), 16), ((true, true, true), (4, 0, 0), 13), ((true, true, true), (4, 0, 2), 28),
  ((true, true, true), (4, 0, 4), 3), ((true, true, true), (4, 0, 5), 5)
]

def S10Lit : List StateTermN :=
[
  ((false, false, false), (0, 3, 4), 29), ((false, false, false), (0, 3, 5), 21), ((false, false, false), (0, 4, 3), 2),
  ((false, false, false), (0, 4, 5), 5), ((false, false, false), (0, 5, 3), 10), ((false, false, false), (0, 5, 4), 26),
  ((false, false, false), (1, 2, 4), 6), ((false, false, false), (1, 3, 4), 19), ((false, false, false), (1, 4, 2), 25),
  ((false, false, false), (1, 4, 3), 12), ((false, false, false), (2, 0, 5), 26), ((false, false, false), (2, 1, 4), 25),
  ((false, false, false), (2, 3, 4), 12), ((false, false, false), (2, 4, 3), 19), ((false, false, false), (3, 0, 5), 10),
  ((false, false, false), (3, 1, 4), 12), ((false, false, false), (3, 2, 4), 19), ((false, false, false), (4, 0, 5), 26),
  ((false, false, false), (4, 1, 2), 6), ((false, false, false), (4, 1, 3), 19), ((false, false, false), (4, 2, 3), 12),
  ((false, false, false), (5, 0, 2), 5), ((false, false, false), (5, 0, 3), 21), ((false, false, false), (5, 0, 4), 5),
  ((false, false, true), (1, 2, 4), 25), ((false, false, true), (1, 3, 3), 8), ((false, false, true), (1, 4, 2), 25),
  ((false, false, true), (2, 4, 1), 6), ((false, false, true), (2, 5, 0), 5), ((false, false, true), (3, 3, 1), 23),
  ((false, false, true), (3, 4, 2), 12), ((false, false, true), (3, 5, 0), 21), ((false, false, true), (3, 5, 1), 20),
  ((false, false, true), (4, 0, 0), 3), ((false, false, true), (4, 2, 1), 6), ((false, false, true), (4, 3, 0), 2),
  ((false, false, true), (4, 3, 3), 8), ((false, false, true), (4, 4, 0), 28), ((false, false, true), (4, 4, 2), 25),
  ((false, false, true), (4, 5, 1), 21), ((false, false, true), (5, 0, 0), 30), ((false, false, true), (5, 2, 0), 5),
  ((false, false, true), (5, 4, 0), 26), ((false, false, true), (5, 5, 0), 2), ((false, true, false), (0, 2, 5), 26),
  ((false, true, false), (0, 3, 5), 10), ((false, true, false), (0, 4, 0), 28), ((false, true, false), (0, 4, 3), 29),
  ((false, true, false), (0, 4, 4), 3), ((false, true, false), (0, 5, 0), 1), ((false, true, false), (0, 5, 2), 26),
  ((false, true, false), (0, 5, 4), 5), ((false, true, false), (0, 5, 5), 29), ((false, true, false), (1, 3, 0), 12),
  ((false, true, false), (1, 3, 5), 11), ((false, true, false), (1, 4, 0), 26), ((false, true, false), (1, 4, 5), 10),
  ((false, true, false), (2, 0, 5), 5), ((false, true, false), (2, 1, 4), 6), ((false, true, false), (2, 3, 4), 19),
  ((false, true, false), (2, 4, 0), 28), ((false, true, false), (2, 4, 4), 6), ((false, true, false), (2, 5, 0), 26),
  ((false, true, false), (3, 0, 5), 21), ((false, true, false), (3, 1, 0), 19), ((false, true, false), (3, 1, 3), 23),
  ((false, true, false), (3, 1, 5), 20), ((false, true, false), (3, 2, 4), 12), ((false, true, false), (3, 3, 1), 8),
  ((false, true, false), (3, 4, 0), 4), ((false, true, false), (3, 4, 1), 19), ((false, true, false), (3, 4, 3), 23),
  ((false, true, false), (3, 5, 0), 10), ((false, true, false), (3, 5, 1), 11), ((false, true, false), (4, 0, 3), 2),
  ((false, true, false), (4, 0, 4), 28), ((false, true, false), (4, 1, 0), 5), ((false, true, false), (4, 1, 2), 6),
  ((false, true, false), (4, 1, 5), 21), ((false, true, false), (4, 2, 0), 3), ((false, true, false), (4, 2, 1), 19),
  ((false, true, false), (4, 2, 4), 25), ((false, true, false), (4, 3, 0), 25), ((false, true, false), (4, 3, 1), 12),
  ((false, true, false), (4, 3, 2), 19), ((false, true, false), (4, 4, 0), 3), ((false, true, false), (4, 4, 2), 6),
  ((false, true, false), (4, 5, 1), 10), ((false, true, false), (5, 0, 2), 5), ((false, true, false), (5, 0, 4), 26),
  ((false, true, false), (5, 0, 5), 2), ((false, true, false), (5, 2, 0), 26), ((false, true, false), (5, 4, 0), 5),
  ((false, true, false), (5, 5, 0), 29), ((false, true, true), (0, 2, 5), 5), ((false, true, true), (0, 3, 4), 2),
  ((false, true, true), (0, 4, 0), 28), ((false, true, true), (0, 4, 3), 29), ((false, true, true), (0, 5, 0), 1),
  ((false, true, true), (0, 5, 2), 26), ((false, true, true), (1, 3, 0), 12), ((false, true, true), (1, 4, 0), 26),
  ((false, true, true), (2, 4, 0), 28), ((false, true, true), (2, 4, 1), 6), ((false, true, true), (3, 1, 0), 19),
  ((false, true, true), (3, 4, 0), 4), ((false, true, true), (3, 4, 1), 19), ((false, true, true), (3, 4, 2), 12),
  ((false, true, true), (4, 0, 0), 3), ((false, true, true), (4, 1, 0), 5), ((false, true, true), (4, 2, 0), 3),
  ((false, true, true), (4, 2, 1), 25), ((false, true, true), (4, 3, 0), 27), ((false, true, true), (4, 3, 1), 12),
  ((false, true, true), (4, 3, 2), 19), ((false, true, true), (5, 0, 0), 30), ((true, false, false), (0, 0, 4), 3),
  ((true, false, false), (0, 0, 5), 30), ((true, false, false), (0, 2, 5), 5), ((true, false, false), (0, 3, 4), 2),
  ((true, false, false), (0, 4, 4), 28), ((true, false, false), (0, 4, 5), 26), ((true, false, false), (0, 5, 2), 5),
  ((true, false, false), (0, 5, 3), 21), ((true, false, false), (0, 5, 5), 2), ((true, false, false), (1, 0, 3), 19),
  ((true, false, false), (1, 0, 4), 5), ((true, false, false), (1, 5, 3), 20), ((true, false, false), (1, 5, 4), 21),
  ((true, false, false), (2, 0, 4), 3), ((true, false, false), (2, 1, 4), 25), ((true, false, false), (2, 4, 3), 12),
  ((true, false, false), (2, 4, 4), 25), ((true, false, false), (3, 0, 1), 12), ((true, false, false), (3, 0, 4), 27),
  ((true, false, false), (3, 1, 4), 12), ((true, false, false), (3, 2, 4), 19), ((true, false, false), (3, 3, 4), 8),
  ((true, false, false), (4, 0, 1), 26), ((true, false, false), (4, 0, 2), 28), ((true, false, false), (4, 0, 3), 4),
  ((true, false, false), (4, 1, 2), 6), ((true, false, false), (4, 1, 3), 19), ((true, false, false), (4, 2, 3), 12),
  ((true, false, true), (0, 2, 5), 26), ((true, false, true), (0, 3, 4), 29), ((true, false, true), (0, 4, 3), 2),
  ((true, false, true), (0, 5, 2), 5), ((true, false, true), (2, 4, 1), 25), ((true, false, true), (2, 5, 0), 26),
  ((true, false, true), (3, 4, 1), 12), ((true, false, true), (3, 4, 2), 19), ((true, false, true), (3, 5, 0), 10),
  ((true, false, true), (4, 2, 1), 6), ((true, false, true), (4, 3, 1), 19), ((true, false, true), (4, 3, 2), 12),
  ((true, false, true), (4, 5, 0), 26), ((true, false, true), (5, 2, 0), 5), ((true, false, true), (5, 3, 0), 21),
  ((true, false, true), (5, 4, 0), 5), ((true, true, false), (0, 0, 4), 28), ((true, true, false), (0, 0, 5), 1),
  ((true, true, false), (0, 4, 0), 3), ((true, true, false), (0, 5, 0), 30), ((true, true, false), (1, 0, 5), 26),
  ((true, true, false), (1, 1, 5), 10), ((true, true, false), (1, 5, 0), 5), ((true, true, false), (1, 5, 1), 21),
  ((true, true, false), (2, 0, 4), 28), ((true, true, false), (2, 1, 4), 6), ((true, true, false), (2, 4, 0), 3),
  ((true, true, false), (2, 5, 0), 5), ((true, true, false), (3, 0, 1), 12), ((true, true, false), (3, 0, 3), 4),
  ((true, true, false), (3, 1, 0), 19), ((true, true, false), (3, 1, 3), 23), ((true, true, false), (3, 3, 0), 27),
  ((true, true, false), (3, 3, 1), 8), ((true, true, false), (3, 4, 1), 19), ((true, true, false), (3, 4, 2), 12),
  ((true, true, false), (3, 5, 0), 21), ((true, true, false), (4, 0, 1), 26), ((true, true, false), (4, 0, 2), 28),
  ((true, true, false), (4, 1, 0), 5), ((true, true, false), (4, 1, 2), 6), ((true, true, false), (4, 2, 0), 3),
  ((true, true, false), (4, 2, 1), 19), ((true, true, false), (4, 3, 1), 12), ((true, true, false), (4, 3, 2), 19),
  ((true, true, false), (4, 5, 0), 5), ((true, true, false), (5, 2, 0), 26), ((true, true, false), (5, 3, 0), 10),
  ((true, true, false), (5, 4, 0), 26), ((true, true, true), (0, 4, 0), 3), ((true, true, true), (0, 5, 0), 30),
  ((true, true, true), (1, 0, 6), 12), ((true, true, true), (1, 1, 5), 21), ((true, true, true), (1, 5, 0), 5),
  ((true, true, true), (1, 5, 1), 21), ((true, true, true), (2, 4, 0), 3), ((true, true, true), (2, 4, 1), 25),
  ((true, true, true), (3, 0, 6), 7), ((true, true, true), (3, 1, 0), 19), ((true, true, true), (3, 1, 5), 20),
  ((true, true, true), (3, 2, 4), 12), ((true, true, true), (3, 3, 0), 27), ((true, true, true), (3, 3, 1), 8),
  ((true, true, true), (3, 3, 3), 15), ((true, true, true), (4, 0, 6), 12), ((true, true, true), (4, 1, 0), 5),
  ((true, true, true), (4, 1, 5), 21), ((true, true, true), (4, 2, 0), 3), ((true, true, true), (4, 2, 1), 25),
  ((true, true, true), (4, 2, 4), 25)
]

def S11Lit : List StateTermN :=
[
  ((false, false, false), (0, 1, 4), 6), ((false, false, false), (0, 1, 5), 29), ((false, false, false), (0, 2, 5), 5),
  ((false, false, false), (0, 3, 4), 2), ((false, false, false), (0, 4, 1), 25), ((false, false, false), (0, 4, 3), 29),
  ((false, false, false), (0, 5, 1), 2), ((false, false, false), (0, 5, 2), 26), ((false, false, false), (1, 0, 4), 25),
  ((false, false, false), (1, 0, 5), 2), ((false, false, false), (1, 2, 5), 21), ((false, false, false), (1, 3, 4), 27),
  ((false, false, false), (1, 4, 3), 4), ((false, false, false), (1, 5, 2), 10), ((false, false, false), (2, 0, 5), 26),
  ((false, false, false), (2, 0, 6), 19), ((false, false, false), (2, 1, 5), 20), ((false, false, false), (3, 0, 4), 29),
  ((false, false, false), (3, 0, 6), 24), ((false, false, false), (3, 1, 4), 4), ((false, false, false), (3, 1, 5), 11),
  ((false, false, false), (3, 2, 5), 20), ((false, false, false), (4, 0, 1), 6), ((false, false, false), (4, 0, 3), 2),
  ((false, false, false), (4, 0, 6), 19), ((false, false, false), (4, 1, 4), 25), ((false, false, false), (4, 2, 4), 6),
  ((false, false, false), (5, 0, 1), 29), ((false, false, false), (5, 0, 2), 5), ((false, false, false), (5, 0, 3), 24),
  ((false, false, false), (5, 0, 4), 26), ((false, false, false), (5, 0, 5), 2), ((false, false, false), (5, 1, 2), 21),
  ((false, false, true), (0, 1, 4), 25), ((false, false, true), (0, 1, 5), 2), ((false, false, true), (0, 2, 5), 26),
  ((false, false, true), (0, 3, 2), 12), ((false, false, true), (0, 3, 5), 17), ((false, false, true), (0, 4, 1), 25),
  ((false, false, true), (0, 4, 2), 26), ((false, false, true), (0, 4, 3), 29), ((false, false, true), (0, 4, 4), 2),
  ((false, false, true), (0, 5, 1), 2), ((false, false, true), (1, 2, 5), 10), ((false, false, true), (1, 3, 5), 11),
  ((false, false, true), (1, 4, 0), 6), ((false, false, true), (1, 4, 3), 4), ((false, false, true), (1, 4, 4), 25),
  ((false, false, true), (1, 5, 0), 29), ((false, false, true), (2, 3, 0), 19), ((false, false, true), (2, 3, 5), 20),
  ((false, false, true), (2, 4, 0), 5), ((false, false, true), (2, 4, 4), 6), ((false, false, true), (2, 5, 1), 21),
  ((false, false, true), (2, 6, 0), 12), ((false, false, true), (3, 4, 0), 2), ((false, false, true), (3, 4, 1), 27),
  ((false, false, true), (3, 4, 4), 27), ((false, false, true), (4, 1, 0), 6), ((false, false, true), (4, 3, 3), 23),
  ((false, false, true), (4, 4, 0), 29), ((false, false, true), (4, 4, 1), 6), ((false, false, true), (4, 4, 3), 4),
  ((false, false, true), (4, 5, 1), 10), ((false, false, true), (4, 6, 0), 19), ((false, false, true), (5, 1, 0), 29),
  ((false, false, true), (5, 2, 0), 5), ((false, false, true), (5, 2, 1), 21), ((false, false, true), (5, 3, 0), 14),
  ((false, false, true), (5, 3, 1), 20), ((false, false, true), (5, 3, 2), 11), ((false, false, true), (5, 4, 2), 10),
  ((false, false, true), (5, 5, 1), 27), ((false, false, true), (5, 6, 0), 11), ((false, true, false), (0, 2, 6), 19),
  ((false, true, false), (0, 3, 5), 24), ((false, true, false), (0, 4, 5), 26), ((false, true, false), (0, 4, 6), 12),
  ((false, true, false), (0, 5, 3), 7), ((false, true, false), (0, 5, 4), 5), ((false, true, false), (0, 5, 6), 20),
  ((false, true, false), (1, 0, 4), 6), ((false, true, false), (1, 0, 5), 29), ((false, true, false), (1, 2, 5), 10),
  ((false, true, false), (1, 3, 4), 4), ((false, true, false), (1, 4, 3), 27), ((false, true, false), (1, 5, 4), 21),
  ((false, true, false), (1, 5, 5), 4), ((false, true, false), (2, 0, 5), 5), ((false, true, false), (2, 0, 6), 12),
  ((false, true, false), (2, 1, 5), 11), ((false, true, false), (2, 4, 4), 25), ((false, true, false), (2, 4, 5), 21),
  ((false, true, false), (2, 5, 1), 10), ((false, true, false), (2, 6, 0), 19), ((false, true, false), (3, 0, 2), 19),
  ((false, true, false), (3, 0, 5), 21), ((false, true, false), (3, 1, 4), 27), ((false, true, false), (3, 1, 5), 20),
  ((false, true, false), (3, 2, 0), 12), ((false, true, false), (3, 2, 5), 11), ((false, true, false), (3, 4, 0), 2),
  ((false, true, false), (3, 4, 3), 8), ((false, true, false), (3, 5, 0), 10), ((false, true, false), (3, 5, 1), 11),
  ((false, true, false), (3, 5, 2), 20), ((false, true, false), (4, 0, 1), 6), ((false, true, false), (4, 0, 2), 5),
  ((false, true, false), (4, 0, 3), 2), ((false, true, false), (4, 0, 4), 29), ((false, true, false), (4, 0, 5), 5),
  ((false, true, false), (4, 0, 6), 19), ((false, true, false), (4, 1, 0), 19), ((false, true, false), (4, 1, 4), 6),
  ((false, true, false), (4, 2, 0), 26), ((false, true, false), (4, 2, 5), 10), ((false, true, false), (4, 3, 0), 27),
  ((false, true, false), (4, 3, 1), 4), ((false, true, false), (4, 3, 4), 4), ((false, true, false), (4, 4, 0), 2),
  ((false, true, false), (4, 4, 1), 25), ((false, true, false), (4, 4, 3), 27), ((false, true, false), (4, 5, 0), 26),
  ((false, true, false), (4, 5, 2), 21), ((false, true, false), (4, 6, 0), 12), ((false, true, false), (5, 0, 1), 29),
  ((false, true, false), (5, 0, 3), 24), ((false, true, false), (5, 0, 4), 26), ((false, true, false), (5, 0, 6), 11),
  ((false, true, false), (5, 1, 0), 4), ((false, true, false), (5, 1, 4), 10), ((false, true, false), (5, 1, 5), 27),
  ((false, true, false), (5, 2, 0), 26), ((false, true, false), (5, 2, 1), 10), ((false, true, false), (5, 3, 0), 7),
  ((false, true, false), (5, 4, 0), 5), ((false, true, false), (5, 4, 1), 21), ((false, true, false), (5, 5, 1), 4),
  ((false, true, false), (5, 6, 0), 20), ((false, true, true), (0, 2, 6), 12), ((false, true, true), (0, 3, 6), 7),
  ((false, true, true), (0, 4, 6), 12), ((false, true, true), (0, 5, 0), 26), ((false, true, true), (0, 5, 3), 7),
  ((false, true, true), (0, 5, 4), 5), ((false, true, true), (0, 5, 5), 29), ((false, true, true), (1, 2, 5), 21),
  ((false, true, true), (1, 3, 5), 20), ((false, true, true), (1, 4, 3), 27), ((false, true, true), (1, 4, 4), 6),
  ((false, true, true), (1, 5, 0), 29), ((false, true, true), (2, 3, 5), 11), ((false, true, true), (2, 4, 0), 5),
  ((false, true, true), (2, 4, 2), 6), ((false, true, true), (2, 4, 4), 25), ((false, true, true), (3, 4, 0), 4),
  ((false, true, true), (3, 4, 1), 27), ((false, true, true), (3, 4, 2), 19), ((false, true, true), (3, 4, 3), 8),
  ((false, true, true), (3, 5, 0), 10), ((false, true, true), (3, 5, 1), 11), ((false, true, true), (4, 2, 0), 26),
  ((false, true, true), (4, 2, 2), 25), ((false, true, true), (4, 3, 0), 27), ((false, true, true), (4, 3, 1), 4),
  ((false, true, true), (4, 3, 2), 12), ((false, true, true), (4, 3, 3), 23), ((false, true, true), (4, 5, 0), 26),
  ((false, true, true), (4, 5, 1), 10), ((false, true, true), (5, 0, 0), 5), ((false, true, true), (5, 1, 0), 2),
  ((false, true, true), (5, 3, 0), 21), ((false, true, true), (5, 3, 1), 20), ((false, true, true), (5, 4, 0), 5),
  ((false, true, true), (5, 4, 1), 21), ((true, false, false), (0, 6, 2), 12), ((true, false, false), (0, 6, 4), 19),
  ((true, false, false), (0, 6, 5), 11), ((true, false, false), (1, 0, 4), 25), ((true, false, false), (1, 0, 5), 2),
  ((true, false, false), (1, 5, 2), 21), ((true, false, false), (1, 5, 4), 10), ((true, false, false), (1, 5, 5), 27),
  ((true, false, false), (2, 0, 5), 26), ((true, false, false), (2, 1, 5), 10), ((true, false, false), (2, 4, 4), 6),
  ((true, false, false), (2, 4, 5), 10), ((true, false, false), (3, 0, 4), 29), ((true, false, false), (3, 1, 4), 4),
  ((true, false, false), (3, 3, 4), 23), ((true, false, false), (4, 0, 1), 6), ((true, false, false), (4, 0, 3), 2),
  ((true, false, false), (4, 1, 3), 27), ((true, false, false), (5, 0, 1), 29), ((true, false, false), (5, 0, 2), 5),
  ((true, false, false), (5, 1, 2), 21), ((true, false, true), (1, 4, 0), 25), ((true, false, true), (1, 5, 0), 2),
  ((true, false, true), (2, 0, 6), 19), ((true, false, true), (2, 1, 5), 10), ((true, false, true), (2, 5, 0), 26),
  ((true, false, true), (2, 5, 1), 10), ((true, false, true), (3, 0, 6), 24), ((true, false, true), (3, 1, 5), 11),
  ((true, false, true), (3, 2, 5), 20), ((true, false, true), (3, 4, 0), 29), ((true, false, true), (3, 4, 1), 4),
  ((true, false, true), (4, 0, 6), 19), ((true, false, true), (4, 1, 0), 6), ((true, false, true), (4, 1, 3), 4),
  ((true, false, true), (4, 1, 4), 25), ((true, false, true), (4, 2, 4), 6), ((true, false, true), (4, 3, 0), 2),
  ((true, false, true), (4, 3, 1), 27), ((true, false, true), (5, 0, 3), 24), ((true, false, true), (5, 0, 4), 26),
  ((true, false, true), (5, 0, 5), 2), ((true, false, true), (5, 1, 0), 29), ((true, false, true), (5, 2, 0), 5),
  ((true, false, true), (5, 2, 1), 21), ((true, true, false), (0, 0, 5), 5), ((true, true, false), (0, 0, 6), 21),
  ((true, true, false), (0, 5, 0), 26), ((true, true, false), (0, 6, 0), 10), ((true, true, false), (1, 0, 4), 6),
  ((true, true, false), (1, 0, 5), 29), ((true, true, false), (2, 0, 5), 5), ((true, true, false), (2, 1, 5), 21),
  ((true, true, false), (2, 5, 1), 21), ((true, true, false), (2, 6, 0), 12), ((true, true, false), (3, 0, 2), 19),
  ((true, true, false), (3, 0, 5), 14), ((true, true, false), (3, 1, 5), 20), ((true, true, false), (3, 2, 0), 12),
  ((true, true, false), (3, 2, 5), 11), ((true, true, false), (3, 4, 0), 2), ((true, true, false), (3, 4, 1), 27),
  ((true, true, false), (3, 5, 0), 17), ((true, true, false), (3, 6, 0), 7), ((true, true, false), (4, 0, 1), 6),
  ((true, true, false), (4, 0, 2), 5), ((true, true, false), (4, 0, 3), 2), ((true, true, false), (4, 0, 4), 29),
  ((true, true, false), (4, 1, 0), 19), ((true, true, false), (4, 1, 3), 27), ((true, true, false), (4, 1, 4), 6),
  ((true, true, false), (4, 2, 0), 26), ((true, true, false), (4, 2, 4), 25), ((true, true, false), (4, 3, 0), 27),
  ((true, true, false), (4, 3, 1), 4), ((true, true, false), (4, 4, 0), 2), ((true, true, false), (4, 6, 0), 12),
  ((true, true, false), (5, 0, 1), 29), ((true, true, false), (5, 1, 0), 4), ((true, true, false), (5, 2, 0), 26),
  ((true, true, false), (5, 2, 1), 10), ((true, true, false), (5, 3, 0), 7), ((true, true, false), (5, 4, 0), 5),
  ((true, true, false), (5, 5, 0), 29), ((true, true, true), (0, 0, 5), 26), ((true, true, true), (0, 0, 6), 10),
  ((true, true, true), (0, 6, 0), 10), ((true, true, true), (1, 5, 0), 2), ((true, true, true), (2, 0, 6), 12),
  ((true, true, true), (2, 1, 5), 21), ((true, true, true), (2, 4, 0), 26), ((true, true, true), (2, 4, 2), 25),
  ((true, true, true), (3, 0, 5), 7), ((true, true, true), (3, 1, 4), 27), ((true, true, true), (3, 3, 0), 17),
  ((true, true, true), (3, 3, 2), 8), ((true, true, true), (3, 3, 5), 28), ((true, true, true), (4, 0, 5), 5),
  ((true, true, true), (4, 0, 6), 19), ((true, true, true), (4, 1, 3), 4), ((true, true, true), (4, 2, 0), 26),
  ((true, true, true), (4, 2, 2), 25), ((true, true, true), (4, 2, 4), 6), ((true, true, true), (4, 2, 5), 10),
  ((true, true, true), (5, 0, 0), 5), ((true, true, true), (5, 0, 3), 24), ((true, true, true), (5, 0, 4), 26),
  ((true, true, true), (5, 0, 6), 11), ((true, true, true), (5, 1, 0), 2), ((true, true, true), (5, 1, 4), 10),
  ((true, true, true), (5, 1, 5), 27)
]

def S12Lit : List StateTermN :=
[
  ((false, false, false), (0, 1, 5), 21), ((false, false, false), (0, 1, 6), 20), ((false, false, false), (0, 2, 4), 25),
  ((false, false, false), (0, 2, 5), 2), ((false, false, false), (0, 3, 5), 7), ((false, false, false), (0, 4, 2), 6),
  ((false, false, false), (0, 4, 5), 24), ((false, false, false), (0, 5, 1), 10), ((false, false, false), (0, 5, 2), 29),
  ((false, false, false), (0, 5, 3), 24), ((false, false, false), (0, 5, 4), 7), ((false, false, false), (0, 6, 1), 11),
  ((false, false, false), (1, 0, 5), 20), ((false, false, false), (1, 0, 6), 22), ((false, false, false), (1, 3, 5), 17),
  ((false, false, false), (1, 4, 5), 21), ((false, false, false), (1, 5, 3), 14), ((false, false, false), (1, 5, 4), 10),
  ((false, false, false), (2, 0, 4), 6), ((false, false, false), (2, 0, 5), 29), ((false, false, false), (2, 0, 6), 19),
  ((false, false, false), (2, 1, 6), 24), ((false, false, false), (2, 4, 5), 10), ((false, false, false), (2, 5, 4), 21),
  ((false, false, false), (3, 0, 5), 17), ((false, false, false), (3, 0, 6), 23), ((false, false, false), (3, 1, 5), 14),
  ((false, false, false), (4, 0, 4), 1), ((false, false, false), (4, 0, 5), 7), ((false, false, false), (4, 0, 6), 12),
  ((false, false, false), (4, 1, 4), 29), ((false, false, false), (5, 0, 1), 21), ((false, false, false), (5, 0, 4), 24),
  ((false, false, false), (5, 0, 6), 20), ((false, false, false), (5, 1, 3), 14), ((false, false, false), (6, 0, 1), 20),
  ((false, false, false), (6, 0, 3), 8), ((false, false, false), (6, 0, 4), 19), ((false, false, false), (6, 0, 5), 11),
  ((false, false, true), (0, 1, 5), 10), ((false, false, true), (0, 1, 6), 11), ((false, false, true), (0, 2, 6), 19),
  ((false, false, true), (0, 3, 5), 24), ((false, false, true), (0, 4, 2), 6), ((false, false, true), (0, 4, 4), 1),
  ((false, false, true), (0, 5, 2), 29), ((false, false, true), (0, 5, 3), 24), ((false, false, true), (1, 2, 6), 24),
  ((false, false, true), (1, 3, 5), 14), ((false, false, true), (1, 4, 4), 29), ((false, false, true), (1, 5, 0), 21),
  ((false, false, true), (1, 5, 3), 14), ((false, false, true), (1, 6, 0), 20), ((false, false, true), (2, 4, 0), 25),
  ((false, false, true), (2, 5, 0), 2), ((false, false, true), (3, 4, 4), 4), ((false, false, true), (3, 5, 0), 7),
  ((false, false, true), (3, 6, 0), 8), ((false, false, true), (4, 4, 0), 30), ((false, false, true), (4, 4, 3), 27),
  ((false, false, true), (4, 5, 0), 19), ((false, false, true), (4, 5, 3), 14), ((false, false, true), (5, 1, 0), 21),
  ((false, false, true), (5, 2, 2), 10), ((false, false, true), (5, 3, 0), 7), ((false, false, true), (5, 4, 2), 21),
  ((false, false, true), (5, 5, 0), 2), ((false, false, true), (5, 5, 2), 4), ((false, false, true), (5, 6, 0), 20),
  ((false, false, true), (6, 0, 0), 12), ((false, false, true), (6, 1, 0), 20), ((false, false, true), (6, 2, 0), 12),
  ((false, false, true), (6, 2, 1), 7), ((false, false, true), (6, 3, 0), 8), ((false, false, true), (6, 4, 0), 19),
  ((false, false, true), (6, 4, 1), 24), ((false, false, true), (6, 5, 1), 9), ((false, false, true), (6, 6, 0), 14),
  ((false, true, false), (0, 1, 5), 10), ((false, true, false), (0, 1, 6), 11), ((false, true, false), (0, 2, 4), 6),
  ((false, true, false), (0, 2, 5), 29), ((false, true, false), (0, 3, 5), 24), ((false, true, false), (0, 3, 6), 23),
  ((false, true, false), (0, 4, 2), 25), ((false, true, false), (0, 4, 5), 7), ((false, true, false), (0, 4, 6), 12),
  ((false, true, false), (0, 5, 2), 2), ((false, true, false), (0, 5, 3), 7), ((false, true, false), (0, 5, 4), 5),
  ((false, true, false), (0, 5, 5), 29), ((false, true, false), (0, 6, 0), 19), ((false, true, false), (0, 6, 3), 23),
  ((false, true, false), (0, 6, 5), 11), ((false, true, false), (0, 6, 6), 17), ((false, true, false), (1, 0, 5), 11),
  ((false, true, false), (1, 0, 6), 9), ((false, true, false), (1, 4, 4), 2), ((false, true, false), (1, 4, 5), 10),
  ((false, true, false), (1, 4, 6), 7), ((false, true, false), (1, 5, 0), 20), ((false, true, false), (1, 5, 3), 3),
  ((false, true, false), (1, 5, 4), 21), ((false, true, false), (1, 5, 6), 22), ((false, true, false), (1, 6, 0), 11),
  ((false, true, false), (2, 0, 4), 25), ((false, true, false), (2, 0, 5), 2), ((false, true, false), (2, 0, 6), 12),
  ((false, true, false), (2, 1, 6), 7), ((false, true, false), (2, 4, 0), 6), ((false, true, false), (2, 5, 2), 21),
  ((false, true, false), (2, 5, 4), 10), ((false, true, false), (2, 5, 5), 27), ((false, true, false), (2, 6, 0), 19),
  ((false, true, false), (2, 6, 1), 24), ((false, true, false), (3, 0, 5), 14), ((false, true, false), (3, 0, 6), 8),
  ((false, true, false), (3, 1, 5), 17), ((false, true, false), (3, 4, 0), 7), ((false, true, false), (3, 4, 2), 27),
  ((false, true, false), (3, 4, 5), 17), ((false, true, false), (3, 5, 0), 17), ((false, true, false), (3, 5, 1), 14),
  ((false, true, false), (3, 6, 0), 23), ((false, true, false), (4, 0, 4), 30), ((false, true, false), (4, 0, 5), 24),
  ((false, true, false), (4, 0, 6), 19), ((false, true, false), (4, 1, 5), 21), ((false, true, false), (4, 1, 6), 24),
  ((false, true, false), (4, 3, 0), 24), ((false, true, false), (4, 3, 2), 4), ((false, true, false), (4, 3, 4), 27),
  ((false, true, false), (4, 3, 5), 14), ((false, true, false), (4, 4, 0), 1), ((false, true, false), (4, 4, 3), 4),
  ((false, true, false), (4, 5, 0), 7), ((false, true, false), (4, 5, 1), 10), ((false, true, false), (4, 5, 3), 17),
  ((false, true, false), (4, 6, 0), 12), ((false, true, false), (4, 6, 1), 7), ((false, true, false), (5, 0, 4), 26),
  ((false, true, false), (5, 0, 5), 2), ((false, true, false), (5, 1, 3), 14), ((false, true, false), (5, 1, 4), 10),
  ((false, true, false), (5, 1, 6), 9), ((false, true, false), (5, 2, 0), 29), ((false, true, false), (5, 2, 4), 21),
  ((false, true, false), (5, 2, 5), 4), ((false, true, false), (5, 3, 1), 17), ((false, true, false), (5, 4, 0), 5),
  ((false, true, false), (5, 4, 1), 21), ((false, true, false), (5, 4, 2), 10), ((false, true, false), (5, 5, 0), 29),
  ((false, true, false), (5, 5, 2), 27), ((false, true, false), (5, 6, 1), 22), ((false, true, false), (6, 0, 3), 8),
  ((false, true, false), (6, 0, 5), 20), ((false, true, false), (6, 0, 6), 14), ((false, true, false), (6, 1, 0), 11),
  ((false, true, false), (6, 3, 0), 23), ((false, true, false), (6, 5, 0), 11), ((false, true, false), (6, 6, 0), 17),
  ((false, true, true), (0, 1, 5), 21), ((false, true, true), (0, 1, 6), 20), ((false, true, true), (0, 2, 6), 12),
  ((false, true, true), (0, 3, 5), 7), ((false, true, true), (0, 3, 6), 8), ((false, true, true), (0, 4, 2), 25),
  ((false, true, true), (0, 4, 4), 30), ((false, true, true), (0, 4, 6), 19), ((false, true, true), (0, 5, 2), 2),
  ((false, true, true), (0, 5, 3), 7), ((false, true, true), (0, 5, 6), 11), ((false, true, true), (0, 6, 0), 19),
  ((false, true, true), (0, 6, 3), 23), ((false, true, true), (0, 6, 4), 12), ((false, true, true), (0, 6, 5), 20),
  ((false, true, true), (1, 2, 6), 7), ((false, true, true), (1, 4, 1), 12), ((false, true, true), (1, 4, 4), 2),
  ((false, true, true), (1, 4, 5), 10), ((false, true, true), (1, 5, 0), 10), ((false, true, true), (1, 5, 1), 27),
  ((false, true, true), (1, 5, 3), 3), ((false, true, true), (1, 5, 4), 21), ((false, true, true), (2, 4, 5), 21),
  ((false, true, true), (2, 5, 0), 2), ((false, true, true), (2, 5, 1), 10), ((false, true, true), (2, 5, 2), 21),
  ((false, true, true), (2, 5, 4), 10), ((false, true, true), (2, 6, 0), 19), ((false, true, true), (3, 4, 0), 7),
  ((false, true, true), (3, 4, 1), 4), ((false, true, true), (3, 4, 2), 27), ((false, true, true), (3, 5, 0), 24),
  ((false, true, true), (4, 1, 1), 19), ((false, true, true), (4, 3, 0), 24), ((false, true, true), (4, 3, 1), 27),
  ((false, true, true), (4, 3, 2), 4), ((false, true, true), (4, 5, 0), 26), ((false, true, true), (4, 6, 0), 12),
  ((false, true, true), (5, 1, 0), 21), ((false, true, true), (5, 1, 1), 4), ((false, true, true), (5, 2, 0), 29),
  ((false, true, true), (5, 2, 1), 21), ((false, true, true), (5, 2, 2), 10), ((false, true, true), (5, 3, 0), 7),
  ((false, true, true), (5, 4, 0), 5), ((false, true, true), (5, 6, 0), 20), ((false, true, true), (6, 0, 0), 12),
  ((false, true, true), (6, 2, 0), 12), ((false, true, true), (6, 4, 0), 19), ((false, true, true), (6, 5, 0), 11),
  ((true, false, false), (0, 0, 6), 12), ((true, false, false), (0, 3, 6), 8), ((true, false, false), (0, 4, 6), 19),
  ((true, false, false), (0, 5, 1), 21), ((true, false, false), (0, 5, 4), 19), ((true, false, false), (0, 5, 5), 2),
  ((true, false, false), (0, 6, 1), 20), ((true, false, false), (0, 6, 3), 8), ((true, false, false), (0, 6, 5), 20),
  ((true, false, false), (0, 6, 6), 14), ((true, false, false), (1, 0, 6), 11), ((true, false, false), (1, 3, 5), 14),
  ((true, false, false), (1, 4, 4), 29), ((true, false, false), (1, 4, 6), 24), ((true, false, false), (1, 5, 3), 14),
  ((true, false, false), (1, 5, 6), 9), ((true, false, false), (2, 0, 5), 29), ((true, false, false), (2, 2, 5), 10),
  ((true, false, false), (2, 4, 5), 21), ((true, false, false), (2, 5, 5), 4), ((true, false, false), (3, 0, 4), 24),
  ((true, false, false), (3, 2, 4), 4), ((true, false, false), (3, 5, 4), 14), ((true, false, false), (4, 0, 3), 7),
  ((true, false, false), (4, 2, 3), 27), ((true, false, false), (5, 0, 2), 2), ((true, false, false), (6, 0, 1), 20),
  ((true, false, true), (0, 3, 6), 23), ((true, false, true), (0, 4, 6), 12), ((true, false, true), (0, 5, 6), 20),
  ((true, false, true), (0, 6, 3), 8), ((true, false, true), (0, 6, 4), 19), ((true, false, true), (0, 6, 5), 11),
  ((true, false, true), (1, 0, 5), 10), ((true, false, true), (1, 0, 6), 11), ((true, false, true), (1, 3, 5), 17),
  ((true, false, true), (1, 4, 5), 21), ((true, false, true), (1, 5, 0), 10), ((true, false, true), (1, 5, 3), 14),
  ((true, false, true), (1, 5, 4), 10), ((true, false, true), (1, 6, 0), 11), ((true, false, true), (2, 0, 6), 19),
  ((true, false, true), (2, 1, 6), 24), ((true, false, true), (2, 4, 0), 6), ((true, false, true), (2, 4, 5), 10),
  ((true, false, true), (2, 5, 0), 29), ((true, false, true), (2, 5, 4), 21), ((true, false, true), (3, 0, 5), 24),
  ((true, false, true), (3, 1, 5), 14), ((true, false, true), (3, 5, 0), 24), ((true, false, true), (3, 6, 0), 23),
  ((true, false, true), (4, 0, 2), 6), ((true, false, true), (4, 0, 4), 1), ((true, false, true), (4, 1, 4), 29),
  ((true, false, true), (4, 2, 0), 25), ((true, false, true), (4, 5, 0), 7), ((true, false, true), (4, 6, 0), 12),
  ((true, false, true), (5, 0, 2), 29), ((true, false, true), (5, 0, 3), 24), ((true, false, true), (5, 1, 0), 21),
  ((true, false, true), (5, 1, 3), 14), ((true, false, true), (5, 2, 0), 2), ((true, false, true), (5, 3, 0), 7),
  ((true, false, true), (5, 4, 0), 24), ((true, false, true), (5, 6, 0), 20), ((true, false, true), (6, 1, 0), 20),
  ((true, false, true), (6, 3, 0), 8), ((true, false, true), (6, 4, 0), 19), ((true, false, true), (6, 5, 0), 11),
  ((true, true, false), (0, 0, 6), 19), ((true, true, false), (0, 6, 0), 12), ((true, true, false), (1, 0, 6), 20),
  ((true, true, false), (1, 5, 0), 11), ((true, true, false), (1, 6, 0), 20), ((true, true, false), (2, 0, 5), 2),
  ((true, true, false), (2, 2, 5), 21), ((true, true, false), (2, 4, 0), 25), ((true, true, false), (2, 5, 2), 10),
  ((true, true, false), (2, 6, 0), 12), ((true, true, false), (2, 6, 1), 7), ((true, true, false), (3, 0, 5), 14),
  ((true, true, false), (3, 0, 6), 24), ((true, true, false), (3, 1, 5), 17), ((true, true, false), (3, 1, 6), 14),
  ((true, true, false), (3, 2, 5), 20), ((true, true, false), (3, 3, 5), 28), ((true, true, false), (3, 5, 2), 11),
  ((true, true, false), (3, 5, 3), 3), ((true, true, false), (3, 6, 0), 15), ((true, true, false), (3, 6, 1), 17),
  ((true, true, false), (4, 0, 3), 7), ((true, true, false), (4, 0, 4), 29), ((true, true, false), (4, 0, 6), 19),
  ((true, true, false), (4, 1, 4), 2), ((true, true, false), (4, 1, 6), 24), ((true, true, false), (4, 2, 3), 27),
  ((true, true, false), (4, 2, 4), 6), ((true, true, false), (4, 3, 0), 24), ((true, true, false), (4, 3, 2), 4),
  ((true, true, false), (4, 3, 4), 27), ((true, true, false), (4, 4, 0), 1), ((true, true, false), (4, 4, 2), 25),
  ((true, true, false), (4, 4, 3), 4), ((true, true, false), (4, 5, 0), 24), ((true, true, false), (4, 6, 1), 7),
  ((true, true, false), (5, 0, 1), 10), ((true, true, false), (5, 0, 2), 2), ((true, true, false), (5, 0, 4), 26),
  ((true, true, false), (5, 0, 5), 2), ((true, true, false), (5, 1, 4), 10), ((true, true, false), (5, 1, 5), 27),
  ((true, true, false), (5, 2, 0), 29), ((true, true, false), (5, 3, 1), 17), ((true, true, false), (5, 4, 0), 12),
  ((true, true, false), (5, 4, 1), 21), ((true, true, false), (5, 5, 0), 29), ((true, true, false), (5, 5, 1), 4),
  ((true, true, false), (5, 6, 0), 11), ((true, true, false), (6, 1, 0), 11), ((true, true, false), (6, 3, 0), 23),
  ((true, true, false), (6, 4, 0), 12), ((true, true, false), (6, 5, 0), 20), ((true, true, true), (0, 6, 0), 12),
  ((true, true, true), (1, 0, 5), 21), ((true, true, true), (1, 0, 6), 20), ((true, true, true), (1, 4, 1), 19),
  ((true, true, true), (1, 5, 0), 21), ((true, true, true), (1, 5, 1), 4), ((true, true, true), (2, 0, 6), 12),
  ((true, true, true), (2, 1, 6), 7), ((true, true, true), (2, 5, 0), 29), ((true, true, true), (2, 5, 1), 21),
  ((true, true, true), (2, 5, 2), 10), ((true, true, true), (2, 6, 0), 12), ((true, true, true), (3, 0, 3), 23),
  ((true, true, true), (3, 0, 6), 15), ((true, true, true), (3, 1, 6), 17), ((true, true, true), (3, 2, 1), 24),
  ((true, true, true), (3, 2, 6), 14), ((true, true, true), (3, 3, 5), 3), ((true, true, true), (3, 5, 0), 24),
  ((true, true, true), (3, 5, 1), 3), ((true, true, true), (3, 5, 2), 11), ((true, true, true), (3, 5, 3), 3),
  ((true, true, true), (3, 6, 0), 7), ((true, true, true), (4, 0, 2), 6), ((true, true, true), (4, 0, 3), 24),
  ((true, true, true), (4, 0, 4), 1), ((true, true, true), (4, 0, 5), 24), ((true, true, true), (4, 1, 1), 19),
  ((true, true, true), (4, 1, 4), 29), ((true, true, true), (4, 1, 5), 21), ((true, true, true), (4, 2, 0), 25),
  ((true, true, true), (4, 2, 1), 21), ((true, true, true), (4, 2, 6), 24), ((true, true, true), (4, 3, 0), 24),
  ((true, true, true), (4, 3, 1), 27), ((true, true, true), (4, 3, 2), 4), ((true, true, true), (4, 3, 5), 14),
  ((true, true, true), (4, 4, 0), 1), ((true, true, true), (4, 4, 1), 4), ((true, true, true), (4, 4, 2), 25),
  ((true, true, true), (4, 4, 3), 4), ((true, true, true), (4, 4, 4), 29), ((true, true, true), (4, 6, 0), 12),
  ((true, true, true), (5, 0, 2), 29), ((true, true, true), (5, 1, 0), 21), ((true, true, true), (5, 1, 1), 4),
  ((true, true, true), (5, 1, 3), 14), ((true, true, true), (5, 1, 5), 4), ((true, true, true), (5, 1, 6), 9),
  ((true, true, true), (5, 3, 0), 7), ((true, true, true), (5, 4, 0), 5), ((true, true, true), (5, 5, 0), 29),
  ((true, true, true), (6, 0, 3), 8), ((true, true, true), (6, 0, 5), 20), ((true, true, true), (6, 0, 6), 14)
]

theorem stateAfterN_6_eq : stateAfterN 6 = S6Lit := by decide +kernel
theorem stateAfterN_9_eq : stepStateN (stepStateN (stepStateN S6Lit)) = S9Lit := by decide +kernel
theorem stateAfterN_10_eq : stepStateN S9Lit = S10Lit := by decide +kernel
theorem stateAfterN_11_eq : stepStateN S10Lit = S11Lit := by decide +kernel
theorem stateAfterN_12_eq : stepStateN S11Lit = S12Lit := by decide +kernel

theorem stateAfter_12_eq_toState : stateAfter 12 = toState S12Lit := by
  rw [← toState_stateAfterN 12]
  apply congrArg toState
  have h : stateAfterN 12 = stepStateN (stepStateN (stepStateN (stepStateN (stepStateN (stepStateN (stateAfterN 6)))))) := rfl
  rw [h, stateAfterN_6_eq, stateAfterN_9_eq, stateAfterN_10_eq, stateAfterN_11_eq, stateAfterN_12_eq]

def P0Lit : List PolyTermN :=
[
  ((3, 0, 3), 23), ((3, 0, 4), 24), ((3, 0, 5), 7), ((3, 0, 6), 8), ((3, 2, 1), 24),
  ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 4, 0), 14), ((3, 4, 1), 4),
  ((3, 4, 2), 23), ((3, 4, 4), 4), ((3, 4, 5), 17), ((3, 5, 0), 3), ((3, 5, 1), 17),
  ((3, 5, 2), 22), ((3, 5, 3), 6), ((3, 5, 4), 14), ((3, 6, 0), 14), ((3, 6, 1), 17),
  ((4, 0, 2), 12), ((4, 0, 3), 7), ((4, 0, 5), 24), ((4, 0, 6), 19), ((4, 1, 1), 7),
  ((4, 1, 4), 27), ((4, 1, 5), 11), ((4, 1, 6), 17), ((4, 2, 0), 19), ((4, 2, 1), 21),
  ((4, 2, 3), 23), ((4, 2, 4), 6), ((4, 2, 6), 24), ((4, 3, 0), 3), ((4, 3, 1), 23),
  ((4, 3, 2), 16), ((4, 3, 4), 23), ((4, 3, 5), 28), ((4, 4, 0), 2), ((4, 4, 1), 4),
  ((4, 4, 2), 19), ((4, 4, 3), 8), ((4, 4, 4), 29), ((4, 5, 0), 21), ((4, 5, 1), 10),
  ((4, 6, 0), 17), ((4, 6, 1), 14), ((5, 0, 3), 24), ((5, 0, 4), 14), ((5, 0, 5), 4),
  ((5, 0, 6), 20), ((5, 1, 0), 22), ((5, 1, 1), 8), ((5, 1, 3), 25), ((5, 1, 4), 20),
  ((5, 1, 6), 18), ((5, 2, 0), 27), ((5, 2, 1), 21), ((5, 2, 2), 20), ((5, 2, 4), 21),
  ((5, 2, 5), 4), ((5, 3, 0), 28), ((5, 3, 1), 3), ((5, 4, 0), 20), ((5, 4, 1), 11),
  ((5, 5, 0), 27), ((5, 5, 1), 4), ((5, 6, 0), 9), ((5, 6, 1), 22), ((6, 0, 0), 24),
  ((6, 0, 1), 9), ((6, 0, 3), 24), ((6, 0, 4), 19), ((6, 0, 5), 20), ((6, 0, 6), 28),
  ((6, 2, 0), 24), ((6, 2, 1), 7), ((6, 4, 0), 7), ((6, 4, 1), 24), ((6, 5, 0), 22),
  ((6, 5, 1), 9)
]

def P1Lit : List PolyTermN :=
[
  ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17), ((3, 3, 0), 8),
  ((3, 4, 0), 24), ((3, 4, 2), 4), ((3, 4, 4), 27), ((3, 4, 5), 14), ((3, 5, 0), 21),
  ((3, 5, 1), 3), ((3, 5, 2), 20), ((3, 5, 3), 25), ((3, 5, 4), 17), ((3, 6, 0), 9),
  ((3, 6, 1), 28), ((3, 6, 2), 17), ((4, 0, 2), 12), ((4, 0, 4), 2), ((4, 0, 5), 10),
  ((4, 0, 6), 7), ((4, 1, 1), 24), ((4, 1, 2), 10), ((4, 1, 3), 8), ((4, 1, 4), 27),
  ((4, 1, 5), 10), ((4, 1, 6), 14), ((4, 2, 0), 19), ((4, 3, 0), 21), ((4, 3, 2), 23),
  ((4, 3, 4), 8), ((4, 3, 5), 3), ((4, 4, 0), 27), ((4, 4, 1), 4), ((4, 4, 2), 6),
  ((4, 4, 3), 23), ((4, 4, 4), 2), ((4, 5, 0), 7), ((4, 6, 0), 19), ((4, 6, 1), 17),
  ((4, 6, 2), 7), ((5, 0, 1), 9), ((5, 0, 2), 27), ((5, 0, 3), 3), ((5, 0, 4), 14),
  ((5, 0, 5), 27), ((5, 0, 6), 13), ((5, 1, 1), 23), ((5, 1, 2), 10), ((5, 1, 3), 3),
  ((5, 1, 4), 11), ((5, 1, 5), 4), ((5, 1, 6), 22), ((5, 2, 0), 8), ((5, 2, 2), 11),
  ((5, 2, 4), 20), ((5, 2, 5), 23), ((5, 3, 0), 7), ((5, 4, 0), 14), ((5, 4, 1), 20),
  ((5, 4, 2), 21), ((5, 5, 0), 4), ((5, 5, 1), 23), ((5, 5, 2), 4), ((5, 6, 0), 20),
  ((6, 0, 0), 7), ((6, 0, 1), 13), ((6, 0, 2), 7), ((6, 0, 3), 30), ((6, 0, 4), 17),
  ((6, 0, 5), 9), ((6, 0, 6), 3), ((6, 1, 0), 9), ((6, 1, 2), 24), ((6, 1, 4), 7),
  ((6, 1, 5), 22), ((6, 3, 0), 8), ((6, 4, 0), 19), ((6, 5, 0), 11)
]

def P2Lit : List PolyTermN :=
[
  ((0, 3, 3), 8), ((0, 3, 4), 7), ((0, 3, 5), 24), ((0, 3, 6), 23), ((0, 4, 2), 19),
  ((0, 4, 3), 24), ((0, 4, 5), 7), ((0, 4, 6), 12), ((0, 5, 1), 11), ((0, 5, 3), 7),
  ((0, 5, 4), 24), ((0, 5, 6), 20), ((0, 6, 0), 24), ((0, 6, 3), 8), ((0, 6, 4), 19),
  ((0, 6, 5), 11), ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11), ((2, 3, 6), 17),
  ((2, 4, 0), 12), ((2, 4, 1), 10), ((2, 4, 3), 8), ((2, 4, 4), 25), ((2, 4, 6), 7),
  ((2, 5, 0), 27), ((2, 5, 1), 21), ((2, 5, 2), 20), ((2, 5, 4), 21), ((2, 5, 5), 4),
  ((2, 6, 0), 24), ((2, 6, 1), 7), ((4, 1, 1), 24), ((4, 1, 4), 4), ((4, 1, 5), 20),
  ((4, 1, 6), 14), ((4, 3, 0), 14), ((4, 3, 1), 4), ((4, 3, 2), 23), ((4, 3, 4), 4),
  ((4, 3, 5), 17), ((4, 4, 0), 29), ((4, 4, 1), 27), ((4, 4, 2), 12), ((4, 4, 3), 23),
  ((4, 4, 4), 2), ((4, 6, 0), 7), ((4, 6, 1), 24), ((5, 0, 1), 20), ((5, 0, 4), 24),
  ((5, 0, 5), 27), ((5, 0, 6), 22), ((5, 1, 0), 9), ((5, 1, 1), 23), ((5, 1, 3), 6),
  ((5, 1, 4), 11), ((5, 1, 6), 13), ((5, 2, 0), 8), ((5, 2, 1), 20), ((5, 2, 2), 22),
  ((5, 2, 4), 20), ((5, 2, 5), 23), ((5, 3, 1), 11), ((5, 3, 2), 9), ((5, 3, 3), 25),
  ((5, 3, 4), 17), ((5, 4, 0), 21), ((5, 4, 1), 10), ((5, 5, 0), 4), ((5, 5, 1), 27),
  ((5, 6, 0), 22), ((5, 6, 1), 9), ((6, 0, 0), 14), ((6, 0, 1), 22), ((6, 0, 3), 30),
  ((6, 0, 4), 24), ((6, 0, 6), 3), ((6, 2, 0), 14), ((6, 2, 1), 17), ((6, 3, 0), 17),
  ((6, 3, 1), 14), ((6, 5, 0), 9), ((6, 5, 1), 22)
]

def P3Lit : List PolyTermN :=
[
  ((0, 3, 3), 23), ((0, 3, 4), 24), ((0, 3, 5), 7), ((0, 3, 6), 8), ((0, 4, 2), 12),
  ((0, 4, 3), 7), ((0, 4, 5), 24), ((0, 4, 6), 19), ((0, 5, 1), 20), ((0, 5, 3), 24),
  ((0, 5, 4), 7), ((0, 5, 6), 11), ((0, 6, 0), 7), ((0, 6, 3), 23), ((0, 6, 4), 12),
  ((0, 6, 5), 20), ((2, 1, 3), 24), ((2, 1, 4), 21), ((2, 1, 5), 10), ((2, 1, 6), 7),
  ((2, 4, 0), 19), ((2, 4, 3), 27), ((2, 4, 4), 6), ((2, 4, 5), 10), ((2, 5, 0), 4),
  ((2, 5, 2), 11), ((2, 5, 3), 20), ((2, 5, 5), 27), ((2, 6, 0), 7), ((2, 6, 1), 17),
  ((2, 6, 3), 14), ((2, 6, 4), 24), ((4, 0, 2), 7), ((4, 0, 3), 17), ((4, 0, 5), 14),
  ((4, 0, 6), 24), ((4, 1, 1), 7), ((4, 1, 3), 27), ((4, 1, 4), 4), ((4, 1, 6), 24),
  ((4, 2, 0), 24), ((4, 2, 3), 8), ((4, 2, 4), 19), ((4, 2, 5), 11), ((4, 4, 0), 2),
  ((4, 4, 1), 27), ((4, 4, 3), 4), ((4, 4, 4), 29), ((4, 5, 0), 17), ((4, 5, 1), 11),
  ((4, 5, 2), 20), ((4, 5, 3), 14), ((5, 0, 1), 13), ((5, 0, 3), 28), ((5, 0, 4), 3),
  ((5, 0, 6), 18), ((5, 1, 0), 20), ((5, 1, 1), 8), ((5, 1, 2), 11), ((5, 1, 3), 20),
  ((5, 1, 4), 21), ((5, 1, 5), 4), ((5, 1, 6), 9), ((5, 2, 0), 23), ((5, 2, 2), 9),
  ((5, 2, 3), 22), ((5, 2, 5), 8), ((5, 3, 0), 3), ((5, 3, 1), 25), ((5, 3, 3), 6),
  ((5, 3, 4), 28), ((5, 4, 0), 14), ((5, 4, 1), 20), ((5, 4, 2), 11), ((5, 4, 3), 17),
  ((6, 0, 0), 17), ((6, 0, 1), 18), ((6, 0, 2), 17), ((6, 0, 3), 15), ((6, 0, 4), 7),
  ((6, 0, 5), 22), ((6, 0, 6), 28), ((6, 1, 0), 22), ((6, 1, 2), 14), ((6, 1, 3), 17),
  ((6, 1, 5), 9)
]

def P4Lit : List PolyTermN :=
[
  ((1, 3, 2), 24), ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 1), 7),
  ((1, 4, 2), 21), ((1, 4, 3), 23), ((1, 4, 4), 4), ((1, 4, 5), 21), ((1, 4, 6), 17),
  ((1, 5, 0), 11), ((1, 5, 1), 8), ((1, 5, 2), 21), ((1, 5, 3), 28), ((1, 5, 4), 20),
  ((1, 5, 5), 27), ((1, 5, 6), 9), ((1, 6, 0), 9), ((1, 6, 2), 24), ((1, 6, 4), 7),
  ((1, 6, 5), 22), ((3, 3, 0), 23), ((3, 4, 0), 24), ((3, 5, 0), 7), ((3, 6, 0), 8),
  ((4, 0, 2), 19), ((4, 0, 4), 29), ((4, 0, 5), 21), ((4, 0, 6), 24), ((4, 2, 0), 12),
  ((4, 3, 0), 24), ((4, 3, 2), 4), ((4, 3, 4), 27), ((4, 3, 5), 14), ((4, 4, 0), 4),
  ((4, 4, 1), 27), ((4, 4, 2), 25), ((4, 4, 3), 8), ((4, 4, 4), 29), ((4, 5, 0), 3),
  ((4, 5, 1), 11), ((4, 5, 2), 10), ((4, 6, 0), 19), ((5, 0, 1), 22), ((5, 0, 2), 4),
  ((5, 0, 3), 28), ((5, 0, 4), 17), ((5, 0, 5), 4), ((5, 0, 6), 18), ((5, 1, 0), 20),
  ((5, 2, 0), 23), ((5, 2, 2), 20), ((5, 2, 4), 11), ((5, 2, 5), 8), ((5, 3, 0), 27),
  ((5, 3, 1), 28), ((5, 3, 2), 11), ((5, 3, 3), 6), ((5, 3, 4), 14), ((5, 4, 0), 7),
  ((5, 5, 0), 27), ((5, 5, 1), 8), ((5, 5, 2), 27), ((5, 6, 0), 11), ((6, 0, 0), 24),
  ((6, 0, 1), 18), ((6, 0, 2), 24), ((6, 0, 3), 1), ((6, 0, 4), 14), ((6, 0, 5), 22),
  ((6, 0, 6), 28), ((6, 1, 0), 13), ((6, 1, 2), 14), ((6, 1, 4), 17), ((6, 1, 5), 18),
  ((6, 3, 0), 6), ((6, 3, 1), 3), ((6, 3, 2), 14), ((6, 4, 0), 5), ((6, 4, 1), 14),
  ((6, 4, 2), 24), ((6, 5, 0), 20)
]

def P5Lit : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 4, 1), 24),
  ((1, 4, 3), 4), ((1, 4, 4), 27), ((1, 4, 6), 7), ((1, 5, 0), 20), ((1, 5, 1), 23),
  ((1, 5, 2), 20), ((1, 5, 3), 14), ((1, 5, 4), 21), ((1, 5, 5), 4), ((1, 5, 6), 22),
  ((1, 6, 0), 22), ((1, 6, 2), 14), ((1, 6, 3), 17), ((1, 6, 5), 9), ((3, 0, 3), 8),
  ((3, 0, 4), 7), ((3, 0, 5), 24), ((3, 0, 6), 23), ((4, 0, 2), 12), ((4, 0, 3), 7),
  ((4, 0, 5), 24), ((4, 0, 6), 19), ((4, 2, 0), 19), ((4, 2, 3), 27), ((4, 2, 4), 6),
  ((4, 2, 5), 10), ((4, 4, 0), 29), ((4, 4, 1), 4), ((4, 4, 3), 27), ((4, 4, 4), 2),
  ((4, 5, 0), 14), ((4, 5, 1), 20), ((4, 5, 2), 11), ((4, 5, 3), 17), ((5, 0, 1), 29),
  ((5, 0, 3), 10), ((5, 0, 4), 21), ((5, 0, 6), 2), ((5, 1, 0), 22), ((5, 1, 3), 28),
  ((5, 1, 4), 20), ((5, 1, 5), 23), ((5, 2, 0), 4), ((5, 2, 2), 11), ((5, 2, 3), 20),
  ((5, 2, 5), 27), ((5, 3, 0), 28), ((5, 3, 1), 6), ((5, 3, 3), 25), ((5, 3, 4), 3),
  ((5, 4, 0), 17), ((5, 4, 1), 11), ((5, 4, 2), 20), ((5, 4, 3), 14), ((6, 0, 0), 7),
  ((6, 0, 1), 13), ((6, 0, 2), 14), ((6, 0, 3), 24), ((6, 0, 4), 12), ((6, 0, 5), 20),
  ((6, 0, 6), 3), ((6, 1, 0), 18), ((6, 1, 2), 3), ((6, 1, 3), 28), ((6, 1, 5), 13),
  ((6, 2, 0), 24), ((6, 2, 1), 14), ((6, 2, 3), 17), ((6, 2, 4), 7)
]

def PLit (p : Fin 6) : List PolyTermN :=
  match p.val with
  | 0 => P0Lit | 1 => P1Lit | 2 => P2Lit | 3 => P3Lit | 4 => P4Lit | _ => P5Lit

theorem collapsePolyN_0_eq : collapsePolyN 0 S12Lit = P0Lit := by decide +kernel
theorem collapsePolyN_1_eq : collapsePolyN 1 S12Lit = P1Lit := by decide +kernel
theorem collapsePolyN_2_eq : collapsePolyN 2 S12Lit = P2Lit := by decide +kernel
theorem collapsePolyN_3_eq : collapsePolyN 3 S12Lit = P3Lit := by decide +kernel
theorem collapsePolyN_4_eq : collapsePolyN 4 S12Lit = P4Lit := by decide +kernel
theorem collapsePolyN_5_eq : collapsePolyN 5 S12Lit = P5Lit := by decide +kernel

theorem collapsePoly_stateAfter12 (p : Fin 6) :
    collapsePoly p (stateAfter 12) = toPoly (PLit p) := by
  rw [stateAfter_12_eq_toState, ← toPoly_collapsePolyN]
  apply congrArg toPoly
  fin_cases p
  · exact collapsePolyN_0_eq
  · exact collapsePolyN_1_eq
  · exact collapsePolyN_2_eq
  · exact collapsePolyN_3_eq
  · exact collapsePolyN_4_eq
  · exact collapsePolyN_5_eq

def V0 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 1
def Q_V0 : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 3, 2), 24),
  ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 2), 21), ((1, 4, 3), 27),
  ((1, 4, 5), 21), ((1, 4, 6), 24), ((1, 5, 2), 10), ((1, 5, 3), 11), ((1, 5, 4), 10),
  ((1, 6, 2), 7), ((1, 6, 3), 17), ((1, 6, 4), 7), ((2, 1, 3), 24), ((2, 1, 4), 21),
  ((2, 1, 5), 10), ((2, 1, 6), 7), ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11),
  ((2, 3, 6), 17), ((2, 4, 1), 10), ((2, 4, 3), 4), ((2, 4, 5), 10), ((2, 4, 6), 7),
  ((2, 5, 1), 21), ((2, 5, 3), 20), ((2, 5, 4), 21), ((2, 6, 1), 24), ((2, 6, 3), 14),
  ((2, 6, 4), 24), ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17),
  ((3, 2, 1), 24), ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 4, 1), 4),
  ((3, 4, 2), 27), ((3, 5, 1), 20), ((3, 5, 2), 11), ((3, 6, 1), 14), ((3, 6, 2), 17),
  ((4, 1, 2), 10), ((4, 1, 3), 4), ((4, 1, 5), 10), ((4, 1, 6), 7), ((4, 2, 1), 21),
  ((4, 2, 3), 27), ((4, 2, 5), 21), ((4, 2, 6), 24), ((4, 3, 1), 27), ((4, 3, 2), 4),
  ((4, 5, 1), 21), ((4, 5, 2), 10), ((4, 6, 1), 24), ((4, 6, 2), 7), ((5, 1, 2), 21),
  ((5, 1, 3), 20), ((5, 1, 4), 21), ((5, 2, 1), 10), ((5, 2, 3), 11), ((5, 2, 4), 10),
  ((5, 3, 1), 11), ((5, 3, 2), 20), ((5, 4, 1), 10), ((5, 4, 2), 21), ((6, 1, 2), 24),
  ((6, 1, 3), 14), ((6, 1, 4), 24), ((6, 2, 1), 7), ((6, 2, 3), 17), ((6, 2, 4), 7),
  ((6, 3, 1), 17), ((6, 3, 2), 14), ((6, 4, 1), 7), ((6, 4, 2), 24)
]
theorem linComb_V0_eq : linCombPolyN V0 PLit = Q_V0 := by decide +kernel

def V1 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | _ => 0
def Q_V1 : List PolyTermN :=
[
  ((0, 3, 3), 8), ((0, 3, 4), 7), ((0, 3, 5), 24), ((0, 3, 6), 23), ((0, 4, 2), 19),
  ((0, 4, 3), 24), ((0, 4, 5), 7), ((0, 4, 6), 12), ((0, 5, 1), 11), ((0, 5, 3), 7),
  ((0, 5, 4), 24), ((0, 5, 6), 20), ((0, 6, 0), 24), ((0, 6, 3), 8), ((0, 6, 4), 19),
  ((0, 6, 5), 11), ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11), ((2, 3, 6), 17),
  ((2, 4, 0), 12), ((2, 4, 1), 10), ((2, 4, 3), 8), ((2, 4, 4), 25), ((2, 4, 6), 7),
  ((2, 5, 0), 27), ((2, 5, 1), 21), ((2, 5, 2), 20), ((2, 5, 4), 21), ((2, 5, 5), 4),
  ((2, 6, 0), 24), ((2, 6, 1), 7), ((3, 0, 3), 23), ((3, 0, 4), 24), ((3, 0, 5), 7),
  ((3, 0, 6), 8), ((3, 2, 1), 24), ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14),
  ((3, 4, 0), 14), ((3, 4, 1), 4), ((3, 4, 2), 23), ((3, 4, 4), 4), ((3, 4, 5), 17),
  ((3, 5, 0), 3), ((3, 5, 1), 17), ((3, 5, 2), 22), ((3, 5, 3), 6), ((3, 5, 4), 14),
  ((3, 6, 0), 14), ((3, 6, 1), 17), ((4, 0, 2), 12), ((4, 0, 3), 7), ((4, 0, 5), 24),
  ((4, 0, 6), 19), ((4, 2, 0), 19), ((4, 2, 1), 21), ((4, 2, 3), 23), ((4, 2, 4), 6),
  ((4, 2, 6), 24), ((4, 3, 0), 17), ((4, 3, 1), 27), ((4, 3, 2), 8), ((4, 3, 4), 27),
  ((4, 3, 5), 14), ((4, 5, 0), 21), ((4, 5, 1), 10), ((4, 6, 0), 24), ((4, 6, 1), 7),
  ((5, 0, 1), 20), ((5, 0, 3), 24), ((5, 0, 4), 7), ((5, 0, 6), 11), ((5, 2, 0), 4),
  ((5, 2, 1), 10), ((5, 2, 2), 11), ((5, 2, 4), 10), ((5, 2, 5), 27), ((5, 3, 0), 28),
  ((5, 3, 1), 14), ((5, 3, 2), 9), ((5, 3, 3), 25), ((5, 3, 4), 17), ((5, 4, 0), 10),
  ((5, 4, 1), 21), ((6, 0, 0), 7), ((6, 0, 3), 23), ((6, 0, 4), 12), ((6, 0, 5), 20),
  ((6, 2, 0), 7), ((6, 2, 1), 24), ((6, 3, 0), 17), ((6, 3, 1), 14), ((6, 4, 0), 7),
  ((6, 4, 1), 24)
]
theorem linComb_V1_eq : linCombPolyN V1 PLit = Q_V1 := by decide +kernel

def V2 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 30 | 1 => 30 | 2 => 30 | 3 => 30 | 4 => 30 | _ => 30
def Q_V2 : List PolyTermN :=
[
  ((1, 2, 3), 24), ((1, 2, 4), 21), ((1, 2, 5), 10), ((1, 2, 6), 7), ((1, 3, 2), 7),
  ((1, 3, 4), 27), ((1, 3, 5), 11), ((1, 3, 6), 17), ((1, 4, 2), 10), ((1, 4, 3), 4),
  ((1, 4, 5), 10), ((1, 4, 6), 7), ((1, 5, 2), 21), ((1, 5, 3), 20), ((1, 5, 4), 21),
  ((1, 6, 2), 24), ((1, 6, 3), 14), ((1, 6, 4), 24), ((2, 1, 3), 7), ((2, 1, 4), 10),
  ((2, 1, 5), 21), ((2, 1, 6), 24), ((2, 3, 1), 24), ((2, 3, 4), 4), ((2, 3, 5), 20),
  ((2, 3, 6), 14), ((2, 4, 1), 21), ((2, 4, 3), 27), ((2, 4, 5), 21), ((2, 4, 6), 24),
  ((2, 5, 1), 10), ((2, 5, 3), 11), ((2, 5, 4), 10), ((2, 6, 1), 7), ((2, 6, 3), 17),
  ((2, 6, 4), 7), ((3, 1, 2), 24), ((3, 1, 4), 4), ((3, 1, 5), 20), ((3, 1, 6), 14),
  ((3, 2, 1), 7), ((3, 2, 4), 27), ((3, 2, 5), 11), ((3, 2, 6), 17), ((3, 4, 1), 27),
  ((3, 4, 2), 4), ((3, 5, 1), 11), ((3, 5, 2), 20), ((3, 6, 1), 17), ((3, 6, 2), 14),
  ((4, 1, 2), 21), ((4, 1, 3), 27), ((4, 1, 5), 21), ((4, 1, 6), 24), ((4, 2, 1), 10),
  ((4, 2, 3), 4), ((4, 2, 5), 10), ((4, 2, 6), 7), ((4, 3, 1), 4), ((4, 3, 2), 27),
  ((4, 5, 1), 10), ((4, 5, 2), 21), ((4, 6, 1), 7), ((4, 6, 2), 24), ((5, 1, 2), 10),
  ((5, 1, 3), 11), ((5, 1, 4), 10), ((5, 2, 1), 21), ((5, 2, 3), 20), ((5, 2, 4), 21),
  ((5, 3, 1), 20), ((5, 3, 2), 11), ((5, 4, 1), 21), ((5, 4, 2), 10), ((6, 1, 2), 7),
  ((6, 1, 3), 17), ((6, 1, 4), 7), ((6, 2, 1), 24), ((6, 2, 3), 14), ((6, 2, 4), 24),
  ((6, 3, 1), 14), ((6, 3, 2), 17), ((6, 4, 1), 24), ((6, 4, 2), 7)
]
theorem linComb_V2_eq : linCombPolyN V2 PLit = Q_V2 := by decide +kernel

def V3 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1 | _ => 0
def Q_V3 : List PolyTermN :=
[
  ((1, 3, 2), 24), ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 1), 7),
  ((1, 4, 2), 21), ((1, 4, 3), 23), ((1, 4, 4), 4), ((1, 4, 5), 21), ((1, 4, 6), 17),
  ((1, 5, 0), 11), ((1, 5, 1), 8), ((1, 5, 2), 21), ((1, 5, 3), 28), ((1, 5, 4), 20),
  ((1, 5, 5), 27), ((1, 5, 6), 9), ((1, 6, 0), 9), ((1, 6, 2), 24), ((1, 6, 4), 7),
  ((1, 6, 5), 22), ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17),
  ((3, 4, 0), 17), ((3, 4, 2), 4), ((3, 4, 4), 27), ((3, 4, 5), 14), ((3, 5, 0), 28),
  ((3, 5, 1), 3), ((3, 5, 2), 20), ((3, 5, 3), 25), ((3, 5, 4), 17), ((3, 6, 0), 17),
  ((3, 6, 1), 28), ((3, 6, 2), 17), ((4, 1, 1), 24), ((4, 1, 2), 10), ((4, 1, 3), 8),
  ((4, 1, 4), 27), ((4, 1, 5), 10), ((4, 1, 6), 14), ((4, 3, 0), 14), ((4, 3, 2), 27),
  ((4, 3, 4), 4), ((4, 3, 5), 17), ((4, 5, 0), 10), ((4, 5, 1), 11), ((4, 5, 2), 10),
  ((4, 6, 0), 7), ((4, 6, 1), 17), ((4, 6, 2), 7), ((5, 1, 0), 20), ((5, 1, 1), 23),
  ((5, 1, 2), 10), ((5, 1, 3), 3), ((5, 1, 4), 11), ((5, 1, 5), 4), ((5, 1, 6), 22),
  ((5, 3, 0), 3), ((5, 3, 1), 28), ((5, 3, 2), 11), ((5, 3, 3), 6), ((5, 3, 4), 14),
  ((5, 4, 0), 21), ((5, 4, 1), 20), ((5, 4, 2), 21), ((6, 1, 0), 22), ((6, 1, 2), 7),
  ((6, 1, 4), 24), ((6, 1, 5), 9), ((6, 3, 0), 14), ((6, 3, 1), 3), ((6, 3, 2), 14),
  ((6, 4, 0), 24), ((6, 4, 1), 14), ((6, 4, 2), 24)
]
theorem linComb_V3_eq : linCombPolyN V3 PLit = Q_V3 := by decide +kernel

def V4 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 1 | 2 => 30 | 3 => 30 | 4 => 30 | _ => 30
def Q_V4 : List PolyTermN :=
[
  ((1, 2, 3), 24), ((1, 2, 4), 21), ((1, 2, 5), 10), ((1, 2, 6), 7), ((1, 3, 2), 7),
  ((1, 3, 4), 27), ((1, 3, 5), 11), ((1, 3, 6), 17), ((1, 4, 2), 10), ((1, 4, 3), 4),
  ((1, 4, 5), 10), ((1, 4, 6), 7), ((1, 5, 2), 21), ((1, 5, 3), 20), ((1, 5, 4), 21),
  ((1, 6, 2), 24), ((1, 6, 3), 14), ((1, 6, 4), 24), ((2, 1, 3), 7), ((2, 1, 4), 10),
  ((2, 1, 5), 21), ((2, 1, 6), 24), ((2, 3, 1), 24), ((2, 3, 4), 4), ((2, 3, 5), 20),
  ((2, 3, 6), 14), ((2, 4, 1), 21), ((2, 4, 3), 27), ((2, 4, 5), 21), ((2, 4, 6), 24),
  ((2, 5, 1), 10), ((2, 5, 3), 11), ((2, 5, 4), 10), ((2, 6, 1), 7), ((2, 6, 3), 17),
  ((2, 6, 4), 7), ((3, 0, 3), 15), ((3, 0, 4), 17), ((3, 0, 5), 14), ((3, 0, 6), 16),
  ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17), ((3, 2, 1), 24),
  ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 3, 0), 16), ((3, 4, 0), 14),
  ((3, 4, 1), 4), ((3, 4, 2), 27), ((3, 5, 0), 17), ((3, 5, 1), 20), ((3, 5, 2), 11),
  ((3, 6, 0), 15), ((3, 6, 1), 14), ((3, 6, 2), 17), ((4, 0, 2), 17), ((4, 0, 3), 14),
  ((4, 0, 4), 4), ((4, 0, 5), 6), ((4, 0, 6), 21), ((4, 1, 2), 10), ((4, 1, 3), 12),
  ((4, 1, 4), 15), ((4, 1, 5), 1), ((4, 1, 6), 24), ((4, 2, 0), 14), ((4, 2, 1), 21),
  ((4, 2, 3), 19), ((4, 2, 4), 12), ((4, 2, 5), 10), ((4, 2, 6), 24), ((4, 3, 0), 17),
  ((4, 3, 1), 19), ((4, 3, 2), 12), ((4, 4, 0), 27), ((4, 4, 1), 16), ((4, 4, 2), 19),
  ((4, 5, 0), 25), ((4, 5, 1), 30), ((4, 5, 2), 21), ((4, 6, 0), 10), ((4, 6, 1), 7),
  ((4, 6, 2), 7), ((5, 0, 1), 18), ((5, 0, 2), 23), ((5, 0, 3), 23), ((5, 0, 4), 25),
  ((5, 0, 6), 4), ((5, 1, 0), 13), ((5, 1, 2), 30), ((5, 1, 3), 5), ((5, 1, 4), 10),
  ((5, 1, 5), 8), ((5, 1, 6), 18), ((5, 2, 0), 8), ((5, 2, 1), 1), ((5, 2, 3), 20),
  ((5, 2, 4), 10), ((5, 2, 5), 23), ((5, 3, 0), 8), ((5, 3, 1), 26), ((5, 3, 2), 11),
  ((5, 4, 0), 6), ((5, 4, 1), 21), ((5, 4, 2), 21), ((5, 5, 1), 23), ((5, 5, 2), 8),
  ((5, 6, 0), 27), ((5, 6, 1), 13), ((6, 0, 1), 13), ((6, 0, 2), 14), ((6, 0, 3), 15),
  ((6, 0, 4), 10), ((6, 0, 5), 27), ((6, 1, 0), 18), ((6, 1, 2), 24), ((6, 1, 3), 17),
  ((6, 1, 4), 21), ((6, 1, 5), 13), ((6, 2, 0), 17), ((6, 2, 1), 7), ((6, 2, 3), 14),
  ((6, 2, 4), 24), ((6, 3, 0), 16), ((6, 3, 1), 14), ((6, 3, 2), 17), ((6, 4, 0), 21),
  ((6, 4, 1), 10), ((6, 4, 2), 7), ((6, 5, 0), 4), ((6, 5, 1), 18)
]
theorem linComb_V4_eq : linCombPolyN V4 PLit = Q_V4 := by decide +kernel

def V5 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | _ => 1
def Q_V5 : List PolyTermN :=
[
  ((0, 3, 3), 23), ((0, 3, 4), 24), ((0, 3, 5), 7), ((0, 3, 6), 8), ((0, 4, 2), 12),
  ((0, 4, 3), 7), ((0, 4, 5), 24), ((0, 4, 6), 19), ((0, 5, 1), 20), ((0, 5, 3), 24),
  ((0, 5, 4), 7), ((0, 5, 6), 11), ((0, 6, 0), 7), ((0, 6, 3), 23), ((0, 6, 4), 12),
  ((0, 6, 5), 20), ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24),
  ((1, 4, 1), 24), ((1, 4, 3), 4), ((1, 4, 4), 27), ((1, 4, 6), 7), ((1, 5, 0), 20),
  ((1, 5, 1), 23), ((1, 5, 2), 20), ((1, 5, 3), 14), ((1, 5, 4), 21), ((1, 5, 5), 4),
  ((1, 5, 6), 22), ((1, 6, 0), 22), ((1, 6, 2), 14), ((1, 6, 3), 17), ((1, 6, 5), 9),
  ((2, 1, 3), 24), ((2, 1, 4), 21), ((2, 1, 5), 10), ((2, 1, 6), 7), ((2, 4, 0), 19),
  ((2, 4, 3), 27), ((2, 4, 4), 6), ((2, 4, 5), 10), ((2, 5, 0), 4), ((2, 5, 2), 11),
  ((2, 5, 3), 20), ((2, 5, 5), 27), ((2, 6, 0), 7), ((2, 6, 1), 17), ((2, 6, 3), 14),
  ((2, 6, 4), 24), ((3, 0, 3), 8), ((3, 0, 4), 7), ((3, 0, 5), 24), ((3, 0, 6), 23),
  ((4, 0, 2), 19), ((4, 0, 3), 24), ((4, 0, 5), 7), ((4, 0, 6), 12), ((4, 1, 1), 7),
  ((4, 1, 3), 27), ((4, 1, 4), 4), ((4, 1, 6), 24), ((4, 2, 0), 12), ((4, 2, 3), 4),
  ((4, 2, 4), 25), ((4, 2, 5), 21), ((5, 0, 1), 11), ((5, 0, 3), 7), ((5, 0, 4), 24),
  ((5, 0, 6), 20), ((5, 1, 0), 11), ((5, 1, 1), 8), ((5, 1, 2), 11), ((5, 1, 3), 17),
  ((5, 1, 4), 10), ((5, 1, 5), 27), ((5, 1, 6), 9), ((5, 2, 0), 27), ((5, 2, 2), 20),
  ((5, 2, 3), 11), ((5, 2, 5), 4), ((6, 0, 0), 24), ((6, 0, 3), 8), ((6, 0, 4), 19),
  ((6, 0, 5), 11), ((6, 1, 0), 9), ((6, 1, 2), 17), ((6, 1, 3), 14), ((6, 1, 5), 22),
  ((6, 2, 0), 24), ((6, 2, 1), 14), ((6, 2, 3), 17), ((6, 2, 4), 7)
]
theorem linComb_V5_eq : linCombPolyN V5 PLit = Q_V5 := by decide +kernel

def V6 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 30 | _ => 30
def Q_V6 : List PolyTermN :=
[
  ((1, 2, 3), 24), ((1, 2, 4), 21), ((1, 2, 5), 10), ((1, 2, 6), 7), ((1, 3, 2), 7),
  ((1, 3, 4), 27), ((1, 3, 5), 11), ((1, 3, 6), 17), ((1, 4, 2), 10), ((1, 4, 3), 4),
  ((1, 4, 5), 10), ((1, 4, 6), 7), ((1, 5, 2), 21), ((1, 5, 3), 20), ((1, 5, 4), 21),
  ((1, 6, 2), 24), ((1, 6, 3), 14), ((1, 6, 4), 24), ((2, 1, 3), 24), ((2, 1, 4), 21),
  ((2, 1, 5), 10), ((2, 1, 6), 7), ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11),
  ((2, 3, 6), 17), ((2, 4, 1), 10), ((2, 4, 3), 4), ((2, 4, 5), 10), ((2, 4, 6), 7),
  ((2, 5, 1), 21), ((2, 5, 3), 20), ((2, 5, 4), 21), ((2, 6, 1), 24), ((2, 6, 3), 14),
  ((2, 6, 4), 24), ((3, 0, 3), 15), ((3, 0, 4), 17), ((3, 0, 5), 14), ((3, 0, 6), 16),
  ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17), ((3, 2, 1), 24),
  ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 3, 0), 16), ((3, 4, 0), 14),
  ((3, 4, 1), 4), ((3, 4, 2), 27), ((3, 5, 0), 17), ((3, 5, 1), 20), ((3, 5, 2), 11),
  ((3, 6, 0), 15), ((3, 6, 1), 14), ((3, 6, 2), 17), ((4, 0, 3), 17), ((4, 0, 4), 4),
  ((4, 0, 5), 3), ((4, 0, 6), 7), ((4, 1, 2), 10), ((4, 1, 3), 4), ((4, 1, 5), 10),
  ((4, 1, 6), 7), ((4, 2, 1), 21), ((4, 2, 3), 4), ((4, 2, 4), 19), ((4, 2, 5), 1),
  ((4, 2, 6), 24), ((4, 3, 0), 14), ((4, 3, 1), 27), ((4, 3, 2), 27), ((4, 3, 4), 8),
  ((4, 3, 5), 3), ((4, 4, 0), 27), ((4, 4, 2), 12), ((4, 4, 3), 23), ((4, 5, 0), 28),
  ((4, 5, 1), 21), ((4, 5, 2), 30), ((4, 5, 3), 28), ((4, 6, 0), 24), ((4, 6, 1), 24),
  ((4, 6, 2), 7), ((5, 0, 1), 22), ((5, 0, 2), 23), ((5, 0, 3), 17), ((5, 0, 4), 17),
  ((5, 0, 5), 23), ((5, 0, 6), 22), ((5, 1, 0), 9), ((5, 1, 2), 21), ((5, 1, 3), 26),
  ((5, 1, 4), 12), ((5, 1, 5), 16), ((5, 2, 0), 8), ((5, 2, 1), 10), ((5, 2, 3), 2),
  ((5, 2, 4), 19), ((5, 2, 5), 23), ((5, 3, 0), 14), ((5, 3, 1), 5), ((5, 3, 2), 29),
  ((5, 3, 4), 28), ((5, 4, 0), 14), ((5, 4, 1), 19), ((5, 4, 2), 12), ((5, 4, 3), 3),
  ((5, 5, 0), 8), ((5, 5, 1), 15), ((5, 5, 2), 8), ((5, 6, 0), 9), ((6, 0, 2), 17),
  ((6, 0, 3), 12), ((6, 0, 4), 10), ((6, 0, 5), 9), ((6, 1, 2), 21), ((6, 1, 3), 20),
  ((6, 1, 4), 21), ((6, 2, 0), 14), ((6, 2, 1), 10), ((6, 2, 3), 14), ((6, 2, 4), 24),
  ((6, 3, 0), 19), ((6, 3, 1), 11), ((6, 3, 2), 17), ((6, 4, 0), 21), ((6, 4, 1), 10),
  ((6, 4, 2), 7), ((6, 5, 0), 22)
]
theorem linComb_V6_eq : linCombPolyN V6 PLit = Q_V6 := by decide +kernel

def V7 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 30 | 1 => 30 | 2 => 30 | 3 => 1 | 4 => 30 | _ => 1
def Q_V7 : List PolyTermN :=
[
  ((0, 3, 3), 15), ((0, 3, 4), 17), ((0, 3, 5), 14), ((0, 3, 6), 16), ((0, 4, 2), 24),
  ((0, 4, 3), 14), ((0, 4, 5), 17), ((0, 4, 6), 7), ((0, 5, 1), 9), ((0, 5, 3), 17),
  ((0, 5, 4), 14), ((0, 5, 6), 22), ((0, 6, 0), 14), ((0, 6, 3), 15), ((0, 6, 4), 24),
  ((0, 6, 5), 9), ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24),
  ((1, 3, 2), 7), ((1, 3, 4), 27), ((1, 3, 5), 11), ((1, 3, 6), 17), ((1, 4, 1), 17),
  ((1, 4, 2), 10), ((1, 4, 3), 12), ((1, 4, 4), 23), ((1, 4, 5), 10), ((1, 4, 6), 21),
  ((1, 5, 0), 9), ((1, 5, 1), 15), ((1, 5, 2), 30), ((1, 5, 3), 17), ((1, 5, 4), 1),
  ((1, 5, 5), 8), ((1, 5, 6), 13), ((1, 6, 0), 13), ((1, 6, 2), 21), ((1, 6, 3), 17),
  ((1, 6, 4), 24), ((1, 6, 5), 18), ((2, 1, 3), 24), ((2, 1, 4), 21), ((2, 1, 5), 10),
  ((2, 1, 6), 7), ((2, 3, 1), 24), ((2, 3, 4), 4), ((2, 3, 5), 20), ((2, 3, 6), 14),
  ((2, 4, 0), 7), ((2, 4, 1), 21), ((2, 4, 3), 19), ((2, 4, 4), 12), ((2, 4, 5), 10),
  ((2, 4, 6), 24), ((2, 5, 0), 8), ((2, 5, 1), 10), ((2, 5, 2), 22), ((2, 5, 3), 20),
  ((2, 5, 4), 10), ((2, 5, 5), 23), ((2, 6, 0), 14), ((2, 6, 1), 10), ((2, 6, 3), 14),
  ((2, 6, 4), 24), ((3, 0, 3), 16), ((3, 0, 4), 14), ((3, 0, 5), 17), ((3, 0, 6), 15),
  ((3, 1, 2), 24), ((3, 1, 4), 4), ((3, 1, 5), 20), ((3, 1, 6), 14), ((3, 2, 1), 7),
  ((3, 2, 4), 27), ((3, 2, 5), 11), ((3, 2, 6), 17), ((3, 4, 1), 27), ((3, 4, 2), 4),
  ((3, 5, 1), 11), ((3, 5, 2), 20), ((3, 6, 1), 17), ((3, 6, 2), 14), ((4, 0, 2), 7),
  ((4, 0, 3), 17), ((4, 0, 5), 14), ((4, 0, 6), 24), ((4, 1, 1), 14), ((4, 1, 2), 21),
  ((4, 1, 3), 19), ((4, 1, 4), 8), ((4, 1, 5), 21), ((4, 1, 6), 10), ((4, 2, 0), 24),
  ((4, 2, 1), 10), ((4, 2, 3), 12), ((4, 2, 4), 19), ((4, 2, 5), 21), ((4, 2, 6), 7),
  ((4, 3, 1), 4), ((4, 3, 2), 27), ((4, 5, 1), 10), ((4, 5, 2), 21), ((4, 6, 1), 7),
  ((4, 6, 2), 24), ((5, 0, 1), 22), ((5, 0, 3), 14), ((5, 0, 4), 17), ((5, 0, 6), 9),
  ((5, 1, 0), 22), ((5, 1, 1), 16), ((5, 1, 2), 1), ((5, 1, 3), 14), ((5, 1, 4), 30),
  ((5, 1, 5), 23), ((5, 1, 6), 18), ((5, 2, 0), 23), ((5, 2, 1), 21), ((5, 2, 2), 9),
  ((5, 2, 3), 11), ((5, 2, 4), 21), ((5, 2, 5), 8), ((5, 3, 1), 20), ((5, 3, 2), 11),
  ((5, 4, 1), 21), ((5, 4, 2), 10), ((6, 0, 0), 17), ((6, 0, 3), 16), ((6, 0, 4), 7),
  ((6, 0, 5), 22), ((6, 1, 0), 18), ((6, 1, 2), 10), ((6, 1, 3), 14), ((6, 1, 4), 7),
  ((6, 1, 5), 13), ((6, 2, 0), 17), ((6, 2, 1), 21), ((6, 2, 3), 17), ((6, 2, 4), 7),
  ((6, 3, 1), 14), ((6, 3, 2), 17), ((6, 4, 1), 24), ((6, 4, 2), 7)
]
theorem linComb_V7_eq : linCombPolyN V7 PLit = Q_V7 := by decide +kernel

def V8 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 30 | 2 => 1 | 3 => 30 | 4 => 30 | _ => 30
def Q_V8 : List PolyTermN :=
[
  ((0, 3, 3), 16), ((0, 3, 4), 14), ((0, 3, 5), 17), ((0, 3, 6), 15), ((0, 4, 2), 7),
  ((0, 4, 3), 17), ((0, 4, 5), 14), ((0, 4, 6), 24), ((0, 5, 1), 22), ((0, 5, 3), 14),
  ((0, 5, 4), 17), ((0, 5, 6), 9), ((0, 6, 0), 17), ((0, 6, 3), 16), ((0, 6, 4), 7),
  ((0, 6, 5), 22), ((1, 2, 3), 24), ((1, 2, 4), 21), ((1, 2, 5), 10), ((1, 2, 6), 7),
  ((1, 3, 2), 7), ((1, 3, 4), 27), ((1, 3, 5), 11), ((1, 3, 6), 17), ((1, 4, 2), 10),
  ((1, 4, 3), 4), ((1, 4, 5), 10), ((1, 4, 6), 7), ((1, 5, 2), 21), ((1, 5, 3), 20),
  ((1, 5, 4), 21), ((1, 6, 2), 24), ((1, 6, 3), 14), ((1, 6, 4), 24), ((2, 1, 3), 7),
  ((2, 1, 4), 10), ((2, 1, 5), 21), ((2, 1, 6), 24), ((2, 3, 1), 7), ((2, 3, 4), 27),
  ((2, 3, 5), 11), ((2, 3, 6), 17), ((2, 4, 0), 24), ((2, 4, 1), 10), ((2, 4, 3), 12),
  ((2, 4, 4), 19), ((2, 4, 5), 21), ((2, 4, 6), 7), ((2, 5, 0), 23), ((2, 5, 1), 21),
  ((2, 5, 2), 9), ((2, 5, 3), 11), ((2, 5, 4), 21), ((2, 5, 5), 8), ((2, 6, 0), 17),
  ((2, 6, 1), 21), ((2, 6, 3), 17), ((2, 6, 4), 7), ((3, 0, 3), 15), ((3, 0, 4), 17),
  ((3, 0, 5), 14), ((3, 0, 6), 16), ((3, 1, 2), 24), ((3, 1, 4), 4), ((3, 1, 5), 20),
  ((3, 1, 6), 14), ((3, 2, 1), 24), ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14),
  ((3, 4, 0), 28), ((3, 4, 1), 4), ((3, 4, 2), 19), ((3, 4, 4), 8), ((3, 4, 5), 3),
  ((3, 5, 0), 6), ((3, 5, 1), 14), ((3, 5, 2), 2), ((3, 5, 3), 12), ((3, 5, 4), 28),
  ((3, 6, 0), 28), ((3, 6, 1), 20), ((3, 6, 2), 14), ((4, 0, 2), 24), ((4, 0, 3), 14),
  ((4, 0, 5), 17), ((4, 0, 6), 7), ((4, 1, 2), 21), ((4, 1, 3), 27), ((4, 1, 5), 21),
  ((4, 1, 6), 24), ((4, 2, 0), 7), ((4, 2, 1), 21), ((4, 2, 3), 19), ((4, 2, 4), 12),
  ((4, 2, 5), 10), ((4, 2, 6), 24), ((4, 3, 0), 3), ((4, 3, 1), 27), ((4, 3, 2), 12),
  ((4, 3, 4), 23), ((4, 3, 5), 28), ((4, 5, 0), 11), ((4, 5, 1), 30), ((4, 5, 2), 21),
  ((4, 6, 0), 17), ((4, 6, 1), 21), ((4, 6, 2), 24), ((5, 0, 1), 9), ((5, 0, 3), 17),
  ((5, 0, 4), 14), ((5, 0, 6), 22), ((5, 1, 2), 10), ((5, 1, 3), 11), ((5, 1, 4), 10),
  ((5, 2, 0), 8), ((5, 2, 1), 10), ((5, 2, 2), 22), ((5, 2, 3), 20), ((5, 2, 4), 10),
  ((5, 2, 5), 23), ((5, 3, 0), 25), ((5, 3, 1), 17), ((5, 3, 2), 29), ((5, 3, 3), 19),
  ((5, 3, 4), 3), ((5, 4, 0), 20), ((5, 4, 1), 1), ((5, 4, 2), 10), ((6, 0, 0), 14),
  ((6, 0, 3), 15), ((6, 0, 4), 24), ((6, 0, 5), 9), ((6, 1, 2), 7), ((6, 1, 3), 17),
  ((6, 1, 4), 7), ((6, 2, 0), 14), ((6, 2, 1), 10), ((6, 2, 3), 14), ((6, 2, 4), 24),
  ((6, 3, 0), 3), ((6, 3, 1), 11), ((6, 3, 2), 17), ((6, 4, 0), 14), ((6, 4, 1), 10),
  ((6, 4, 2), 7)
]
theorem linComb_V8_eq : linCombPolyN V8 PLit = Q_V8 := by decide +kernel

def V9 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 30 | 2 => 1 | 3 => 1 | 4 => 30 | _ => 1
def Q_V9 : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 3, 2), 7),
  ((1, 3, 4), 27), ((1, 3, 5), 11), ((1, 3, 6), 17), ((1, 4, 1), 17), ((1, 4, 2), 10),
  ((1, 4, 3), 12), ((1, 4, 4), 23), ((1, 4, 5), 10), ((1, 4, 6), 21), ((1, 5, 0), 9),
  ((1, 5, 1), 15), ((1, 5, 2), 30), ((1, 5, 3), 17), ((1, 5, 4), 1), ((1, 5, 5), 8),
  ((1, 5, 6), 13), ((1, 6, 0), 13), ((1, 6, 2), 21), ((1, 6, 3), 17), ((1, 6, 4), 24),
  ((1, 6, 5), 18), ((2, 1, 3), 24), ((2, 1, 4), 21), ((2, 1, 5), 10), ((2, 1, 6), 7),
  ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11), ((2, 3, 6), 17), ((2, 4, 1), 10),
  ((2, 4, 3), 4), ((2, 4, 5), 10), ((2, 4, 6), 7), ((2, 5, 1), 21), ((2, 5, 3), 20),
  ((2, 5, 4), 21), ((2, 6, 1), 24), ((2, 6, 3), 14), ((2, 6, 4), 24), ((3, 1, 2), 24),
  ((3, 1, 4), 4), ((3, 1, 5), 20), ((3, 1, 6), 14), ((3, 2, 1), 24), ((3, 2, 4), 4),
  ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 4, 0), 28), ((3, 4, 1), 4), ((3, 4, 2), 19),
  ((3, 4, 4), 8), ((3, 4, 5), 3), ((3, 5, 0), 6), ((3, 5, 1), 14), ((3, 5, 2), 2),
  ((3, 5, 3), 12), ((3, 5, 4), 28), ((3, 6, 0), 28), ((3, 6, 1), 20), ((3, 6, 2), 14),
  ((4, 1, 1), 14), ((4, 1, 2), 21), ((4, 1, 3), 19), ((4, 1, 4), 8), ((4, 1, 5), 21),
  ((4, 1, 6), 10), ((4, 2, 1), 21), ((4, 2, 3), 27), ((4, 2, 5), 21), ((4, 2, 6), 24),
  ((4, 3, 0), 3), ((4, 3, 1), 27), ((4, 3, 2), 12), ((4, 3, 4), 23), ((4, 3, 5), 28),
  ((4, 5, 0), 11), ((4, 5, 1), 30), ((4, 5, 2), 21), ((4, 6, 0), 17), ((4, 6, 1), 21),
  ((4, 6, 2), 24), ((5, 1, 0), 22), ((5, 1, 1), 16), ((5, 1, 2), 1), ((5, 1, 3), 14),
  ((5, 1, 4), 30), ((5, 1, 5), 23), ((5, 1, 6), 18), ((5, 2, 1), 10), ((5, 2, 3), 11),
  ((5, 2, 4), 10), ((5, 3, 0), 25), ((5, 3, 1), 17), ((5, 3, 2), 29), ((5, 3, 3), 19),
  ((5, 3, 4), 3), ((5, 4, 0), 20), ((5, 4, 1), 1), ((5, 4, 2), 10), ((6, 1, 0), 18),
  ((6, 1, 2), 10), ((6, 1, 3), 14), ((6, 1, 4), 7), ((6, 1, 5), 13), ((6, 2, 1), 7),
  ((6, 2, 3), 17), ((6, 2, 4), 7), ((6, 3, 0), 3), ((6, 3, 1), 11), ((6, 3, 2), 17),
  ((6, 4, 0), 14), ((6, 4, 1), 10), ((6, 4, 2), 7)
]
theorem linComb_V9_eq : linCombPolyN V9 PLit = Q_V9 := by decide +kernel

def V10 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0
def Q_V10 : List PolyTermN :=
[
  ((3, 0, 3), 23), ((3, 0, 4), 24), ((3, 0, 5), 7), ((3, 0, 6), 8), ((3, 1, 2), 7),
  ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17), ((3, 2, 1), 24), ((3, 2, 4), 4),
  ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 3, 0), 8), ((3, 4, 0), 7), ((3, 4, 1), 4),
  ((3, 4, 2), 27), ((3, 5, 0), 24), ((3, 5, 1), 20), ((3, 5, 2), 11), ((3, 6, 0), 23),
  ((3, 6, 1), 14), ((3, 6, 2), 17), ((4, 0, 2), 24), ((4, 0, 3), 7), ((4, 0, 4), 2),
  ((4, 0, 5), 3), ((4, 0, 6), 26), ((4, 1, 2), 10), ((4, 1, 3), 8), ((4, 1, 4), 23),
  ((4, 1, 5), 21), ((4, 2, 0), 7), ((4, 2, 1), 21), ((4, 2, 3), 23), ((4, 2, 4), 6),
  ((4, 2, 6), 24), ((4, 3, 0), 24), ((4, 3, 1), 23), ((4, 3, 2), 8), ((4, 4, 0), 29),
  ((4, 4, 1), 8), ((4, 4, 2), 25), ((4, 5, 0), 28), ((4, 5, 1), 10), ((4, 6, 0), 5),
  ((4, 6, 2), 7), ((5, 0, 1), 9), ((5, 0, 2), 27), ((5, 0, 3), 27), ((5, 0, 4), 28),
  ((5, 0, 6), 2), ((5, 1, 0), 22), ((5, 1, 2), 10), ((5, 1, 3), 28), ((5, 1, 5), 4),
  ((5, 1, 6), 9), ((5, 2, 0), 4), ((5, 2, 1), 21), ((5, 2, 4), 10), ((5, 2, 5), 27),
  ((5, 3, 0), 4), ((5, 3, 1), 3), ((5, 4, 0), 3), ((5, 4, 2), 21), ((5, 5, 1), 27),
  ((5, 5, 2), 4), ((5, 6, 0), 29), ((5, 6, 1), 22), ((6, 0, 1), 22), ((6, 0, 2), 7),
  ((6, 0, 3), 23), ((6, 0, 4), 5), ((6, 0, 5), 29), ((6, 1, 0), 9), ((6, 1, 2), 24),
  ((6, 1, 4), 7), ((6, 1, 5), 22), ((6, 2, 0), 24), ((6, 2, 1), 7), ((6, 3, 0), 8),
  ((6, 4, 0), 26), ((6, 4, 1), 24), ((6, 5, 0), 2), ((6, 5, 1), 9)
]
theorem linComb_V10_eq : linCombPolyN V10 PLit = Q_V10 := by decide +kernel

def V11 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 30 | 1 => 30 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 1
def Q_V11 : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 3, 2), 24),
  ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 2), 21), ((1, 4, 3), 27),
  ((1, 4, 5), 21), ((1, 4, 6), 24), ((1, 5, 2), 10), ((1, 5, 3), 11), ((1, 5, 4), 10),
  ((1, 6, 2), 7), ((1, 6, 3), 17), ((1, 6, 4), 7), ((2, 1, 3), 24), ((2, 1, 4), 21),
  ((2, 1, 5), 10), ((2, 1, 6), 7), ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11),
  ((2, 3, 6), 17), ((2, 4, 1), 10), ((2, 4, 3), 4), ((2, 4, 5), 10), ((2, 4, 6), 7),
  ((2, 5, 1), 21), ((2, 5, 3), 20), ((2, 5, 4), 21), ((2, 6, 1), 24), ((2, 6, 3), 14),
  ((2, 6, 4), 24), ((3, 0, 3), 16), ((3, 0, 4), 14), ((3, 0, 5), 17), ((3, 0, 6), 15),
  ((3, 1, 2), 24), ((3, 1, 4), 4), ((3, 1, 5), 20), ((3, 1, 6), 14), ((3, 2, 1), 7),
  ((3, 2, 4), 27), ((3, 2, 5), 11), ((3, 2, 6), 17), ((3, 3, 0), 15), ((3, 4, 0), 17),
  ((3, 4, 1), 27), ((3, 4, 2), 4), ((3, 5, 0), 14), ((3, 5, 1), 11), ((3, 5, 2), 20),
  ((3, 6, 0), 16), ((3, 6, 1), 17), ((3, 6, 2), 14), ((4, 0, 2), 14), ((4, 0, 3), 17),
  ((4, 0, 4), 27), ((4, 0, 5), 25), ((4, 0, 6), 10), ((4, 1, 2), 21), ((4, 1, 3), 19),
  ((4, 1, 4), 16), ((4, 1, 5), 30), ((4, 1, 6), 7), ((4, 2, 0), 17), ((4, 2, 1), 10),
  ((4, 2, 3), 12), ((4, 2, 4), 19), ((4, 2, 5), 21), ((4, 2, 6), 7), ((4, 3, 0), 14),
  ((4, 3, 1), 12), ((4, 3, 2), 19), ((4, 4, 0), 4), ((4, 4, 1), 15), ((4, 4, 2), 12),
  ((4, 5, 0), 6), ((4, 5, 1), 1), ((4, 5, 2), 10), ((4, 6, 0), 21), ((4, 6, 1), 24),
  ((4, 6, 2), 24), ((5, 0, 1), 13), ((5, 0, 2), 8), ((5, 0, 3), 8), ((5, 0, 4), 6),
  ((5, 0, 6), 27), ((5, 1, 0), 18), ((5, 1, 2), 1), ((5, 1, 3), 26), ((5, 1, 4), 21),
  ((5, 1, 5), 23), ((5, 1, 6), 13), ((5, 2, 0), 23), ((5, 2, 1), 30), ((5, 2, 3), 11),
  ((5, 2, 4), 21), ((5, 2, 5), 8), ((5, 3, 0), 23), ((5, 3, 1), 5), ((5, 3, 2), 20),
  ((5, 4, 0), 25), ((5, 4, 1), 10), ((5, 4, 2), 10), ((5, 5, 1), 8), ((5, 5, 2), 23),
  ((5, 6, 0), 4), ((5, 6, 1), 18), ((6, 0, 1), 18), ((6, 0, 2), 17), ((6, 0, 3), 16),
  ((6, 0, 4), 21), ((6, 0, 5), 4), ((6, 1, 0), 13), ((6, 1, 2), 7), ((6, 1, 3), 14),
  ((6, 1, 4), 10), ((6, 1, 5), 18), ((6, 2, 0), 14), ((6, 2, 1), 24), ((6, 2, 3), 17),
  ((6, 2, 4), 7), ((6, 3, 0), 15), ((6, 3, 1), 17), ((6, 3, 2), 14), ((6, 4, 0), 10),
  ((6, 4, 1), 21), ((6, 4, 2), 24), ((6, 5, 0), 27), ((6, 5, 1), 13)
]
theorem linComb_V11_eq : linCombPolyN V11 PLit = Q_V11 := by decide +kernel

def V12 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | _ => 0
def Q_V12 : List PolyTermN :=
[
  ((2, 1, 3), 24), ((2, 1, 4), 21), ((2, 1, 5), 10), ((2, 1, 6), 7), ((2, 3, 1), 7),
  ((2, 3, 4), 27), ((2, 3, 5), 11), ((2, 3, 6), 17), ((2, 4, 1), 10), ((2, 4, 3), 4),
  ((2, 4, 5), 10), ((2, 4, 6), 7), ((2, 5, 1), 21), ((2, 5, 3), 20), ((2, 5, 4), 21),
  ((2, 6, 1), 24), ((2, 6, 3), 14), ((2, 6, 4), 24), ((4, 0, 2), 7), ((4, 0, 3), 17),
  ((4, 0, 5), 14), ((4, 0, 6), 24), ((4, 1, 3), 27), ((4, 1, 4), 8), ((4, 1, 5), 20),
  ((4, 1, 6), 7), ((4, 2, 0), 24), ((4, 2, 3), 8), ((4, 2, 4), 19), ((4, 2, 5), 11),
  ((4, 3, 0), 14), ((4, 3, 1), 4), ((4, 3, 2), 23), ((4, 3, 4), 4), ((4, 3, 5), 17),
  ((4, 4, 1), 23), ((4, 4, 2), 12), ((4, 4, 3), 27), ((4, 5, 0), 17), ((4, 5, 1), 11),
  ((4, 5, 2), 20), ((4, 5, 3), 14), ((4, 6, 0), 7), ((4, 6, 1), 24), ((5, 0, 1), 2),
  ((5, 0, 3), 28), ((5, 0, 4), 27), ((5, 0, 5), 27), ((5, 0, 6), 9), ((5, 1, 0), 29),
  ((5, 1, 2), 11), ((5, 1, 3), 26), ((5, 1, 4), 1), ((5, 1, 5), 4), ((5, 1, 6), 22),
  ((5, 2, 1), 20), ((5, 2, 3), 22), ((5, 2, 4), 20), ((5, 3, 0), 3), ((5, 3, 1), 5),
  ((5, 3, 2), 9), ((5, 3, 4), 14), ((5, 4, 0), 4), ((5, 4, 1), 30), ((5, 4, 2), 11),
  ((5, 4, 3), 17), ((5, 5, 0), 4), ((5, 5, 1), 27), ((5, 6, 0), 22), ((5, 6, 1), 9),
  ((6, 0, 1), 9), ((6, 0, 2), 17), ((6, 0, 3), 14), ((6, 0, 5), 22), ((6, 1, 0), 22),
  ((6, 1, 2), 14), ((6, 1, 3), 17), ((6, 1, 5), 9), ((6, 2, 0), 14), ((6, 2, 1), 17),
  ((6, 3, 0), 17), ((6, 3, 1), 14), ((6, 5, 0), 9), ((6, 5, 1), 22)
]
theorem linComb_V12_eq : linCombPolyN V12 PLit = Q_V12 := by decide +kernel

def V13 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 30 | 1 => 30 | 2 => 30 | 3 => 30 | 4 => 1 | _ => 1
def Q_V13 : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 3, 2), 24),
  ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 2), 21), ((1, 4, 3), 27),
  ((1, 4, 5), 21), ((1, 4, 6), 24), ((1, 5, 2), 10), ((1, 5, 3), 11), ((1, 5, 4), 10),
  ((1, 6, 2), 7), ((1, 6, 3), 17), ((1, 6, 4), 7), ((2, 1, 3), 7), ((2, 1, 4), 10),
  ((2, 1, 5), 21), ((2, 1, 6), 24), ((2, 3, 1), 24), ((2, 3, 4), 4), ((2, 3, 5), 20),
  ((2, 3, 6), 14), ((2, 4, 1), 21), ((2, 4, 3), 27), ((2, 4, 5), 21), ((2, 4, 6), 24),
  ((2, 5, 1), 10), ((2, 5, 3), 11), ((2, 5, 4), 10), ((2, 6, 1), 7), ((2, 6, 3), 17),
  ((2, 6, 4), 7), ((3, 0, 3), 16), ((3, 0, 4), 14), ((3, 0, 5), 17), ((3, 0, 6), 15),
  ((3, 1, 2), 24), ((3, 1, 4), 4), ((3, 1, 5), 20), ((3, 1, 6), 14), ((3, 2, 1), 7),
  ((3, 2, 4), 27), ((3, 2, 5), 11), ((3, 2, 6), 17), ((3, 3, 0), 15), ((3, 4, 0), 17),
  ((3, 4, 1), 27), ((3, 4, 2), 4), ((3, 5, 0), 14), ((3, 5, 1), 11), ((3, 5, 2), 20),
  ((3, 6, 0), 16), ((3, 6, 1), 17), ((3, 6, 2), 14), ((4, 0, 3), 14), ((4, 0, 4), 27),
  ((4, 0, 5), 28), ((4, 0, 6), 24), ((4, 1, 2), 21), ((4, 1, 3), 27), ((4, 1, 5), 21),
  ((4, 1, 6), 24), ((4, 2, 1), 10), ((4, 2, 3), 27), ((4, 2, 4), 12), ((4, 2, 5), 30),
  ((4, 2, 6), 7), ((4, 3, 0), 17), ((4, 3, 1), 4), ((4, 3, 2), 4), ((4, 3, 4), 23),
  ((4, 3, 5), 28), ((4, 4, 0), 4), ((4, 4, 2), 19), ((4, 4, 3), 8), ((4, 5, 0), 3),
  ((4, 5, 1), 10), ((4, 5, 2), 1), ((4, 5, 3), 3), ((4, 6, 0), 7), ((4, 6, 1), 7),
  ((4, 6, 2), 24), ((5, 0, 1), 9), ((5, 0, 2), 8), ((5, 0, 3), 14), ((5, 0, 4), 14),
  ((5, 0, 5), 8), ((5, 0, 6), 9), ((5, 1, 0), 22), ((5, 1, 2), 10), ((5, 1, 3), 5),
  ((5, 1, 4), 19), ((5, 1, 5), 15), ((5, 2, 0), 23), ((5, 2, 1), 21), ((5, 2, 3), 29),
  ((5, 2, 4), 12), ((5, 2, 5), 8), ((5, 3, 0), 17), ((5, 3, 1), 26), ((5, 3, 2), 2),
  ((5, 3, 4), 3), ((5, 4, 0), 17), ((5, 4, 1), 12), ((5, 4, 2), 19), ((5, 4, 3), 28),
  ((5, 5, 0), 23), ((5, 5, 1), 16), ((5, 5, 2), 23), ((5, 6, 0), 22), ((6, 0, 2), 14),
  ((6, 0, 3), 19), ((6, 0, 4), 21), ((6, 0, 5), 22), ((6, 1, 2), 10), ((6, 1, 3), 11),
  ((6, 1, 4), 10), ((6, 2, 0), 17), ((6, 2, 1), 21), ((6, 2, 3), 17), ((6, 2, 4), 7),
  ((6, 3, 0), 12), ((6, 3, 1), 20), ((6, 3, 2), 14), ((6, 4, 0), 10), ((6, 4, 1), 21),
  ((6, 4, 2), 24), ((6, 5, 0), 9)
]
theorem linComb_V13_eq : linCombPolyN V13 PLit = Q_V13 := by decide +kernel

def V14 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | _ => 1
def Q_V14 : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 3, 2), 24),
  ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 2), 21), ((1, 4, 3), 27),
  ((1, 4, 5), 21), ((1, 4, 6), 24), ((1, 5, 2), 10), ((1, 5, 3), 11), ((1, 5, 4), 10),
  ((1, 6, 2), 7), ((1, 6, 3), 17), ((1, 6, 4), 7), ((3, 0, 3), 8), ((3, 0, 4), 7),
  ((3, 0, 5), 24), ((3, 0, 6), 23), ((3, 3, 0), 23), ((3, 4, 0), 24), ((3, 5, 0), 7),
  ((3, 6, 0), 8), ((4, 0, 3), 7), ((4, 0, 4), 29), ((4, 0, 5), 14), ((4, 0, 6), 12),
  ((4, 2, 3), 27), ((4, 2, 4), 6), ((4, 2, 5), 10), ((4, 3, 0), 24), ((4, 3, 2), 4),
  ((4, 3, 4), 27), ((4, 3, 5), 14), ((4, 4, 0), 2), ((4, 4, 2), 25), ((4, 4, 3), 4),
  ((4, 5, 0), 17), ((4, 5, 2), 21), ((4, 5, 3), 17), ((4, 6, 0), 19), ((5, 0, 1), 20),
  ((5, 0, 2), 4), ((5, 0, 3), 7), ((5, 0, 4), 7), ((5, 0, 5), 4), ((5, 0, 6), 20),
  ((5, 1, 0), 11), ((5, 1, 3), 28), ((5, 1, 4), 20), ((5, 1, 5), 23), ((5, 2, 0), 27),
  ((5, 2, 3), 20), ((5, 2, 4), 11), ((5, 2, 5), 4), ((5, 3, 0), 24), ((5, 3, 1), 3),
  ((5, 3, 2), 11), ((5, 3, 4), 17), ((5, 4, 0), 24), ((5, 4, 1), 11), ((5, 4, 2), 20),
  ((5, 4, 3), 14), ((5, 5, 0), 27), ((5, 5, 1), 8), ((5, 5, 2), 27), ((5, 6, 0), 11),
  ((6, 0, 2), 7), ((6, 0, 3), 25), ((6, 0, 4), 26), ((6, 0, 5), 11), ((6, 1, 2), 17),
  ((6, 1, 3), 28), ((6, 1, 4), 17), ((6, 2, 0), 24), ((6, 2, 1), 14), ((6, 2, 3), 17),
  ((6, 2, 4), 7), ((6, 3, 0), 6), ((6, 3, 1), 3), ((6, 3, 2), 14), ((6, 4, 0), 5),
  ((6, 4, 1), 14), ((6, 4, 2), 24), ((6, 5, 0), 20)
]
theorem linComb_V14_eq : linCombPolyN V14 PLit = Q_V14 := by decide +kernel

def V15 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 1 | 2 => 30 | 3 => 30 | 4 => 1 | _ => 1
def Q_V15 : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 3, 2), 24),
  ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 2), 21), ((1, 4, 3), 27),
  ((1, 4, 5), 21), ((1, 4, 6), 24), ((1, 5, 2), 10), ((1, 5, 3), 11), ((1, 5, 4), 10),
  ((1, 6, 2), 7), ((1, 6, 3), 17), ((1, 6, 4), 7), ((2, 1, 3), 7), ((2, 1, 4), 10),
  ((2, 1, 5), 21), ((2, 1, 6), 24), ((2, 3, 1), 24), ((2, 3, 4), 4), ((2, 3, 5), 20),
  ((2, 3, 6), 14), ((2, 4, 1), 21), ((2, 4, 3), 27), ((2, 4, 5), 21), ((2, 4, 6), 24),
  ((2, 5, 1), 10), ((2, 5, 3), 11), ((2, 5, 4), 10), ((2, 6, 1), 7), ((2, 6, 3), 17),
  ((2, 6, 4), 7), ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17),
  ((3, 2, 1), 24), ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 4, 1), 4),
  ((3, 4, 2), 27), ((3, 5, 1), 20), ((3, 5, 2), 11), ((3, 6, 1), 14), ((3, 6, 2), 17),
  ((4, 0, 2), 17), ((4, 0, 3), 28), ((4, 0, 5), 3), ((4, 0, 6), 14), ((4, 1, 2), 10),
  ((4, 1, 3), 12), ((4, 1, 4), 15), ((4, 1, 5), 1), ((4, 1, 6), 24), ((4, 2, 0), 14),
  ((4, 2, 1), 21), ((4, 2, 3), 11), ((4, 2, 4), 24), ((4, 2, 5), 30), ((4, 2, 6), 24),
  ((4, 3, 0), 3), ((4, 3, 1), 19), ((4, 3, 2), 20), ((4, 3, 4), 23), ((4, 3, 5), 28),
  ((4, 4, 1), 16), ((4, 4, 2), 7), ((4, 4, 3), 8), ((4, 5, 0), 28), ((4, 5, 1), 30),
  ((4, 5, 2), 1), ((4, 5, 3), 3), ((4, 6, 0), 17), ((4, 6, 1), 7), ((4, 6, 2), 7),
  ((5, 0, 1), 27), ((5, 0, 3), 6), ((5, 0, 4), 8), ((5, 0, 5), 8), ((5, 0, 6), 13),
  ((5, 1, 0), 4), ((5, 1, 2), 30), ((5, 1, 3), 30), ((5, 1, 4), 19), ((5, 1, 5), 23),
  ((5, 1, 6), 18), ((5, 2, 1), 1), ((5, 2, 3), 29), ((5, 2, 4), 1), ((5, 3, 0), 25),
  ((5, 3, 1), 1), ((5, 3, 2), 2), ((5, 3, 4), 3), ((5, 4, 0), 23), ((5, 4, 1), 12),
  ((5, 4, 2), 30), ((5, 4, 3), 28), ((5, 5, 0), 23), ((5, 5, 1), 8), ((5, 6, 0), 18),
  ((5, 6, 1), 13), ((6, 0, 1), 13), ((6, 0, 2), 28), ((6, 0, 3), 3), ((6, 0, 5), 18),
  ((6, 1, 0), 18), ((6, 1, 2), 27), ((6, 1, 3), 11), ((6, 1, 4), 24), ((6, 1, 5), 13),
  ((6, 2, 0), 3), ((6, 2, 1), 4), ((6, 2, 3), 17), ((6, 2, 4), 7), ((6, 3, 0), 28),
  ((6, 3, 1), 20), ((6, 3, 2), 14), ((6, 4, 1), 7), ((6, 4, 2), 24), ((6, 5, 0), 13),
  ((6, 5, 1), 18)
]
theorem linComb_V15_eq : linCombPolyN V15 PLit = Q_V15 := by decide +kernel

def V16 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0
def Q_V16 : List PolyTermN :=
[
  ((3, 0, 3), 23), ((3, 0, 4), 24), ((3, 0, 5), 7), ((3, 0, 6), 8), ((3, 2, 1), 24),
  ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 4, 0), 14), ((3, 4, 1), 4),
  ((3, 4, 2), 23), ((3, 4, 4), 4), ((3, 4, 5), 17), ((3, 5, 0), 3), ((3, 5, 1), 17),
  ((3, 5, 2), 22), ((3, 5, 3), 6), ((3, 5, 4), 14), ((3, 6, 0), 14), ((3, 6, 1), 17),
  ((4, 0, 2), 12), ((4, 0, 3), 7), ((4, 0, 5), 24), ((4, 0, 6), 19), ((4, 1, 1), 7),
  ((4, 1, 4), 27), ((4, 1, 5), 11), ((4, 1, 6), 17), ((4, 2, 0), 19), ((4, 2, 1), 21),
  ((4, 2, 3), 23), ((4, 2, 4), 6), ((4, 2, 6), 24), ((4, 3, 0), 3), ((4, 3, 1), 23),
  ((4, 3, 2), 16), ((4, 3, 4), 23), ((4, 3, 5), 28), ((4, 4, 0), 2), ((4, 4, 1), 4),
  ((4, 4, 2), 19), ((4, 4, 3), 8), ((4, 4, 4), 29), ((4, 5, 0), 21), ((4, 5, 1), 10),
  ((4, 6, 0), 17), ((4, 6, 1), 14), ((5, 0, 3), 24), ((5, 0, 4), 14), ((5, 0, 5), 4),
  ((5, 0, 6), 20), ((5, 1, 0), 22), ((5, 1, 1), 8), ((5, 1, 3), 25), ((5, 1, 4), 20),
  ((5, 1, 6), 18), ((5, 2, 0), 27), ((5, 2, 1), 21), ((5, 2, 2), 20), ((5, 2, 4), 21),
  ((5, 2, 5), 4), ((5, 3, 0), 28), ((5, 3, 1), 3), ((5, 4, 0), 20), ((5, 4, 1), 11),
  ((5, 5, 0), 27), ((5, 5, 1), 4), ((5, 6, 0), 9), ((5, 6, 1), 22), ((6, 0, 0), 24),
  ((6, 0, 1), 9), ((6, 0, 3), 24), ((6, 0, 4), 19), ((6, 0, 5), 20), ((6, 0, 6), 28),
  ((6, 2, 0), 24), ((6, 2, 1), 7), ((6, 4, 0), 7), ((6, 4, 1), 24), ((6, 5, 0), 22),
  ((6, 5, 1), 9)
]
theorem linComb_V16_eq : linCombPolyN V16 PLit = Q_V16 := by decide +kernel

def V17 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0
def Q_V17 : List PolyTermN :=
[
  ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17), ((3, 3, 0), 8),
  ((3, 4, 0), 24), ((3, 4, 2), 4), ((3, 4, 4), 27), ((3, 4, 5), 14), ((3, 5, 0), 21),
  ((3, 5, 1), 3), ((3, 5, 2), 20), ((3, 5, 3), 25), ((3, 5, 4), 17), ((3, 6, 0), 9),
  ((3, 6, 1), 28), ((3, 6, 2), 17), ((4, 0, 2), 12), ((4, 0, 4), 2), ((4, 0, 5), 10),
  ((4, 0, 6), 7), ((4, 1, 1), 24), ((4, 1, 2), 10), ((4, 1, 3), 8), ((4, 1, 4), 27),
  ((4, 1, 5), 10), ((4, 1, 6), 14), ((4, 2, 0), 19), ((4, 3, 0), 21), ((4, 3, 2), 23),
  ((4, 3, 4), 8), ((4, 3, 5), 3), ((4, 4, 0), 27), ((4, 4, 1), 4), ((4, 4, 2), 6),
  ((4, 4, 3), 23), ((4, 4, 4), 2), ((4, 5, 0), 7), ((4, 6, 0), 19), ((4, 6, 1), 17),
  ((4, 6, 2), 7), ((5, 0, 1), 9), ((5, 0, 2), 27), ((5, 0, 3), 3), ((5, 0, 4), 14),
  ((5, 0, 5), 27), ((5, 0, 6), 13), ((5, 1, 1), 23), ((5, 1, 2), 10), ((5, 1, 3), 3),
  ((5, 1, 4), 11), ((5, 1, 5), 4), ((5, 1, 6), 22), ((5, 2, 0), 8), ((5, 2, 2), 11),
  ((5, 2, 4), 20), ((5, 2, 5), 23), ((5, 3, 0), 7), ((5, 4, 0), 14), ((5, 4, 1), 20),
  ((5, 4, 2), 21), ((5, 5, 0), 4), ((5, 5, 1), 23), ((5, 5, 2), 4), ((5, 6, 0), 20),
  ((6, 0, 0), 7), ((6, 0, 1), 13), ((6, 0, 2), 7), ((6, 0, 3), 30), ((6, 0, 4), 17),
  ((6, 0, 5), 9), ((6, 0, 6), 3), ((6, 1, 0), 9), ((6, 1, 2), 24), ((6, 1, 4), 7),
  ((6, 1, 5), 22), ((6, 3, 0), 8), ((6, 4, 0), 19), ((6, 5, 0), 11)
]
theorem linComb_V17_eq : linCombPolyN V17 PLit = Q_V17 := by decide +kernel

def V18 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 30 | 4 => 1 | _ => 30
def Q_V18 : List PolyTermN :=
[
  ((0, 3, 3), 16), ((0, 3, 4), 14), ((0, 3, 5), 17), ((0, 3, 6), 15), ((0, 4, 2), 7),
  ((0, 4, 3), 17), ((0, 4, 5), 14), ((0, 4, 6), 24), ((0, 5, 1), 22), ((0, 5, 3), 14),
  ((0, 5, 4), 17), ((0, 5, 6), 9), ((0, 6, 0), 17), ((0, 6, 3), 16), ((0, 6, 4), 7),
  ((0, 6, 5), 22), ((1, 2, 3), 24), ((1, 2, 4), 21), ((1, 2, 5), 10), ((1, 2, 6), 7),
  ((1, 3, 2), 24), ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 1), 14),
  ((1, 4, 2), 21), ((1, 4, 3), 19), ((1, 4, 4), 8), ((1, 4, 5), 21), ((1, 4, 6), 10),
  ((1, 5, 0), 22), ((1, 5, 1), 16), ((1, 5, 2), 1), ((1, 5, 3), 14), ((1, 5, 4), 30),
  ((1, 5, 5), 23), ((1, 5, 6), 18), ((1, 6, 0), 18), ((1, 6, 2), 10), ((1, 6, 3), 14),
  ((1, 6, 4), 7), ((1, 6, 5), 13), ((2, 1, 3), 7), ((2, 1, 4), 10), ((2, 1, 5), 21),
  ((2, 1, 6), 24), ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11), ((2, 3, 6), 17),
  ((2, 4, 0), 24), ((2, 4, 1), 10), ((2, 4, 3), 12), ((2, 4, 4), 19), ((2, 4, 5), 21),
  ((2, 4, 6), 7), ((2, 5, 0), 23), ((2, 5, 1), 21), ((2, 5, 2), 9), ((2, 5, 3), 11),
  ((2, 5, 4), 21), ((2, 5, 5), 8), ((2, 6, 0), 17), ((2, 6, 1), 21), ((2, 6, 3), 17),
  ((2, 6, 4), 7), ((3, 0, 3), 15), ((3, 0, 4), 17), ((3, 0, 5), 14), ((3, 0, 6), 16),
  ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17), ((3, 2, 1), 24),
  ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 4, 1), 4), ((3, 4, 2), 27),
  ((3, 5, 1), 20), ((3, 5, 2), 11), ((3, 6, 1), 14), ((3, 6, 2), 17), ((4, 0, 2), 24),
  ((4, 0, 3), 14), ((4, 0, 5), 17), ((4, 0, 6), 7), ((4, 1, 1), 17), ((4, 1, 2), 10),
  ((4, 1, 3), 12), ((4, 1, 4), 23), ((4, 1, 5), 10), ((4, 1, 6), 21), ((4, 2, 0), 7),
  ((4, 2, 1), 21), ((4, 2, 3), 19), ((4, 2, 4), 12), ((4, 2, 5), 10), ((4, 2, 6), 24),
  ((4, 3, 1), 27), ((4, 3, 2), 4), ((4, 5, 1), 21), ((4, 5, 2), 10), ((4, 6, 1), 24),
  ((4, 6, 2), 7), ((5, 0, 1), 9), ((5, 0, 3), 17), ((5, 0, 4), 14), ((5, 0, 6), 22),
  ((5, 1, 0), 9), ((5, 1, 1), 15), ((5, 1, 2), 30), ((5, 1, 3), 17), ((5, 1, 4), 1),
  ((5, 1, 5), 8), ((5, 1, 6), 13), ((5, 2, 0), 8), ((5, 2, 1), 10), ((5, 2, 2), 22),
  ((5, 2, 3), 20), ((5, 2, 4), 10), ((5, 2, 5), 23), ((5, 3, 1), 11), ((5, 3, 2), 20),
  ((5, 4, 1), 10), ((5, 4, 2), 21), ((6, 0, 0), 14), ((6, 0, 3), 15), ((6, 0, 4), 24),
  ((6, 0, 5), 9), ((6, 1, 0), 13), ((6, 1, 2), 21), ((6, 1, 3), 17), ((6, 1, 4), 24),
  ((6, 1, 5), 18), ((6, 2, 0), 14), ((6, 2, 1), 10), ((6, 2, 3), 14), ((6, 2, 4), 24),
  ((6, 3, 1), 17), ((6, 3, 2), 14), ((6, 4, 1), 7), ((6, 4, 2), 24)
]
theorem linComb_V18_eq : linCombPolyN V18 PLit = Q_V18 := by decide +kernel

def V19 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | _ => 0
def Q_V19 : List PolyTermN :=
[
  ((0, 3, 3), 8), ((0, 3, 4), 7), ((0, 3, 5), 24), ((0, 3, 6), 23), ((0, 4, 2), 19),
  ((0, 4, 3), 24), ((0, 4, 5), 7), ((0, 4, 6), 12), ((0, 5, 1), 11), ((0, 5, 3), 7),
  ((0, 5, 4), 24), ((0, 5, 6), 20), ((0, 6, 0), 24), ((0, 6, 3), 8), ((0, 6, 4), 19),
  ((0, 6, 5), 11), ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11), ((2, 3, 6), 17),
  ((2, 4, 0), 12), ((2, 4, 1), 10), ((2, 4, 3), 8), ((2, 4, 4), 25), ((2, 4, 6), 7),
  ((2, 5, 0), 27), ((2, 5, 1), 21), ((2, 5, 2), 20), ((2, 5, 4), 21), ((2, 5, 5), 4),
  ((2, 6, 0), 24), ((2, 6, 1), 7), ((4, 1, 1), 24), ((4, 1, 4), 4), ((4, 1, 5), 20),
  ((4, 1, 6), 14), ((4, 3, 0), 14), ((4, 3, 1), 4), ((4, 3, 2), 23), ((4, 3, 4), 4),
  ((4, 3, 5), 17), ((4, 4, 0), 29), ((4, 4, 1), 27), ((4, 4, 2), 12), ((4, 4, 3), 23),
  ((4, 4, 4), 2), ((4, 6, 0), 7), ((4, 6, 1), 24), ((5, 0, 1), 20), ((5, 0, 4), 24),
  ((5, 0, 5), 27), ((5, 0, 6), 22), ((5, 1, 0), 9), ((5, 1, 1), 23), ((5, 1, 3), 6),
  ((5, 1, 4), 11), ((5, 1, 6), 13), ((5, 2, 0), 8), ((5, 2, 1), 20), ((5, 2, 2), 22),
  ((5, 2, 4), 20), ((5, 2, 5), 23), ((5, 3, 1), 11), ((5, 3, 2), 9), ((5, 3, 3), 25),
  ((5, 3, 4), 17), ((5, 4, 0), 21), ((5, 4, 1), 10), ((5, 5, 0), 4), ((5, 5, 1), 27),
  ((5, 6, 0), 22), ((5, 6, 1), 9), ((6, 0, 0), 14), ((6, 0, 1), 22), ((6, 0, 3), 30),
  ((6, 0, 4), 24), ((6, 0, 6), 3), ((6, 2, 0), 14), ((6, 2, 1), 17), ((6, 3, 0), 17),
  ((6, 3, 1), 14), ((6, 5, 0), 9), ((6, 5, 1), 22)
]
theorem linComb_V19_eq : linCombPolyN V19 PLit = Q_V19 := by decide +kernel

def V20 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | _ => 0
def Q_V20 : List PolyTermN :=
[
  ((0, 3, 3), 23), ((0, 3, 4), 24), ((0, 3, 5), 7), ((0, 3, 6), 8), ((0, 4, 2), 12),
  ((0, 4, 3), 7), ((0, 4, 5), 24), ((0, 4, 6), 19), ((0, 5, 1), 20), ((0, 5, 3), 24),
  ((0, 5, 4), 7), ((0, 5, 6), 11), ((0, 6, 0), 7), ((0, 6, 3), 23), ((0, 6, 4), 12),
  ((0, 6, 5), 20), ((2, 1, 3), 24), ((2, 1, 4), 21), ((2, 1, 5), 10), ((2, 1, 6), 7),
  ((2, 4, 0), 19), ((2, 4, 3), 27), ((2, 4, 4), 6), ((2, 4, 5), 10), ((2, 5, 0), 4),
  ((2, 5, 2), 11), ((2, 5, 3), 20), ((2, 5, 5), 27), ((2, 6, 0), 7), ((2, 6, 1), 17),
  ((2, 6, 3), 14), ((2, 6, 4), 24), ((4, 0, 2), 7), ((4, 0, 3), 17), ((4, 0, 5), 14),
  ((4, 0, 6), 24), ((4, 1, 1), 7), ((4, 1, 3), 27), ((4, 1, 4), 4), ((4, 1, 6), 24),
  ((4, 2, 0), 24), ((4, 2, 3), 8), ((4, 2, 4), 19), ((4, 2, 5), 11), ((4, 4, 0), 2),
  ((4, 4, 1), 27), ((4, 4, 3), 4), ((4, 4, 4), 29), ((4, 5, 0), 17), ((4, 5, 1), 11),
  ((4, 5, 2), 20), ((4, 5, 3), 14), ((5, 0, 1), 13), ((5, 0, 3), 28), ((5, 0, 4), 3),
  ((5, 0, 6), 18), ((5, 1, 0), 20), ((5, 1, 1), 8), ((5, 1, 2), 11), ((5, 1, 3), 20),
  ((5, 1, 4), 21), ((5, 1, 5), 4), ((5, 1, 6), 9), ((5, 2, 0), 23), ((5, 2, 2), 9),
  ((5, 2, 3), 22), ((5, 2, 5), 8), ((5, 3, 0), 3), ((5, 3, 1), 25), ((5, 3, 3), 6),
  ((5, 3, 4), 28), ((5, 4, 0), 14), ((5, 4, 1), 20), ((5, 4, 2), 11), ((5, 4, 3), 17),
  ((6, 0, 0), 17), ((6, 0, 1), 18), ((6, 0, 2), 17), ((6, 0, 3), 15), ((6, 0, 4), 7),
  ((6, 0, 5), 22), ((6, 0, 6), 28), ((6, 1, 0), 22), ((6, 1, 2), 14), ((6, 1, 3), 17),
  ((6, 1, 5), 9)
]
theorem linComb_V20_eq : linCombPolyN V20 PLit = Q_V20 := by decide +kernel

def V21 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 30 | 1 => 1 | 2 => 30 | 3 => 1 | 4 => 1 | _ => 1
def Q_V21 : List PolyTermN :=
[
  ((0, 3, 3), 15), ((0, 3, 4), 17), ((0, 3, 5), 14), ((0, 3, 6), 16), ((0, 4, 2), 24),
  ((0, 4, 3), 14), ((0, 4, 5), 17), ((0, 4, 6), 7), ((0, 5, 1), 9), ((0, 5, 3), 17),
  ((0, 5, 4), 14), ((0, 5, 6), 22), ((0, 6, 0), 14), ((0, 6, 3), 15), ((0, 6, 4), 24),
  ((0, 6, 5), 9), ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24),
  ((1, 3, 2), 24), ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 2), 21),
  ((1, 4, 3), 27), ((1, 4, 5), 21), ((1, 4, 6), 24), ((1, 5, 2), 10), ((1, 5, 3), 11),
  ((1, 5, 4), 10), ((1, 6, 2), 7), ((1, 6, 3), 17), ((1, 6, 4), 7), ((2, 1, 3), 24),
  ((2, 1, 4), 21), ((2, 1, 5), 10), ((2, 1, 6), 7), ((2, 3, 1), 24), ((2, 3, 4), 4),
  ((2, 3, 5), 20), ((2, 3, 6), 14), ((2, 4, 0), 7), ((2, 4, 1), 21), ((2, 4, 3), 19),
  ((2, 4, 4), 12), ((2, 4, 5), 10), ((2, 4, 6), 24), ((2, 5, 0), 8), ((2, 5, 1), 10),
  ((2, 5, 2), 22), ((2, 5, 3), 20), ((2, 5, 4), 10), ((2, 5, 5), 23), ((2, 6, 0), 14),
  ((2, 6, 1), 10), ((2, 6, 3), 14), ((2, 6, 4), 24), ((3, 0, 3), 16), ((3, 0, 4), 14),
  ((3, 0, 5), 17), ((3, 0, 6), 15), ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11),
  ((3, 1, 6), 17), ((3, 2, 1), 7), ((3, 2, 4), 27), ((3, 2, 5), 11), ((3, 2, 6), 17),
  ((3, 4, 0), 3), ((3, 4, 1), 27), ((3, 4, 2), 12), ((3, 4, 4), 23), ((3, 4, 5), 28),
  ((3, 5, 0), 25), ((3, 5, 1), 17), ((3, 5, 2), 29), ((3, 5, 3), 19), ((3, 5, 4), 3),
  ((3, 6, 0), 3), ((3, 6, 1), 11), ((3, 6, 2), 17), ((4, 0, 2), 7), ((4, 0, 3), 17),
  ((4, 0, 5), 14), ((4, 0, 6), 24), ((4, 1, 2), 10), ((4, 1, 3), 4), ((4, 1, 5), 10),
  ((4, 1, 6), 7), ((4, 2, 0), 24), ((4, 2, 1), 10), ((4, 2, 3), 12), ((4, 2, 4), 19),
  ((4, 2, 5), 21), ((4, 2, 6), 7), ((4, 3, 0), 28), ((4, 3, 1), 4), ((4, 3, 2), 19),
  ((4, 3, 4), 8), ((4, 3, 5), 3), ((4, 5, 0), 20), ((4, 5, 1), 1), ((4, 5, 2), 10),
  ((4, 6, 0), 14), ((4, 6, 1), 10), ((4, 6, 2), 7), ((5, 0, 1), 22), ((5, 0, 3), 14),
  ((5, 0, 4), 17), ((5, 0, 6), 9), ((5, 1, 2), 21), ((5, 1, 3), 20), ((5, 1, 4), 21),
  ((5, 2, 0), 23), ((5, 2, 1), 21), ((5, 2, 2), 9), ((5, 2, 3), 11), ((5, 2, 4), 21),
  ((5, 2, 5), 8), ((5, 3, 0), 6), ((5, 3, 1), 14), ((5, 3, 2), 2), ((5, 3, 3), 12),
  ((5, 3, 4), 28), ((5, 4, 0), 11), ((5, 4, 1), 30), ((5, 4, 2), 21), ((6, 0, 0), 17),
  ((6, 0, 3), 16), ((6, 0, 4), 7), ((6, 0, 5), 22), ((6, 1, 2), 24), ((6, 1, 3), 14),
  ((6, 1, 4), 24), ((6, 2, 0), 17), ((6, 2, 1), 21), ((6, 2, 3), 17), ((6, 2, 4), 7),
  ((6, 3, 0), 28), ((6, 3, 1), 20), ((6, 3, 2), 14), ((6, 4, 0), 17), ((6, 4, 1), 21),
  ((6, 4, 2), 24)
]
theorem linComb_V21_eq : linCombPolyN V21 PLit = Q_V21 := by decide +kernel

def V22 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | _ => 0
def Q_V22 : List PolyTermN :=
[
  ((1, 3, 2), 24), ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 1), 7),
  ((1, 4, 2), 21), ((1, 4, 3), 23), ((1, 4, 4), 4), ((1, 4, 5), 21), ((1, 4, 6), 17),
  ((1, 5, 0), 11), ((1, 5, 1), 8), ((1, 5, 2), 21), ((1, 5, 3), 28), ((1, 5, 4), 20),
  ((1, 5, 5), 27), ((1, 5, 6), 9), ((1, 6, 0), 9), ((1, 6, 2), 24), ((1, 6, 4), 7),
  ((1, 6, 5), 22), ((3, 3, 0), 23), ((3, 4, 0), 24), ((3, 5, 0), 7), ((3, 6, 0), 8),
  ((4, 0, 2), 19), ((4, 0, 4), 29), ((4, 0, 5), 21), ((4, 0, 6), 24), ((4, 2, 0), 12),
  ((4, 3, 0), 24), ((4, 3, 2), 4), ((4, 3, 4), 27), ((4, 3, 5), 14), ((4, 4, 0), 4),
  ((4, 4, 1), 27), ((4, 4, 2), 25), ((4, 4, 3), 8), ((4, 4, 4), 29), ((4, 5, 0), 3),
  ((4, 5, 1), 11), ((4, 5, 2), 10), ((4, 6, 0), 19), ((5, 0, 1), 22), ((5, 0, 2), 4),
  ((5, 0, 3), 28), ((5, 0, 4), 17), ((5, 0, 5), 4), ((5, 0, 6), 18), ((5, 1, 0), 20),
  ((5, 2, 0), 23), ((5, 2, 2), 20), ((5, 2, 4), 11), ((5, 2, 5), 8), ((5, 3, 0), 27),
  ((5, 3, 1), 28), ((5, 3, 2), 11), ((5, 3, 3), 6), ((5, 3, 4), 14), ((5, 4, 0), 7),
  ((5, 5, 0), 27), ((5, 5, 1), 8), ((5, 5, 2), 27), ((5, 6, 0), 11), ((6, 0, 0), 24),
  ((6, 0, 1), 18), ((6, 0, 2), 24), ((6, 0, 3), 1), ((6, 0, 4), 14), ((6, 0, 5), 22),
  ((6, 0, 6), 28), ((6, 1, 0), 13), ((6, 1, 2), 14), ((6, 1, 4), 17), ((6, 1, 5), 18),
  ((6, 3, 0), 6), ((6, 3, 1), 3), ((6, 3, 2), 14), ((6, 4, 0), 5), ((6, 4, 1), 14),
  ((6, 4, 2), 24), ((6, 5, 0), 20)
]
theorem linComb_V22_eq : linCombPolyN V22 PLit = Q_V22 := by decide +kernel

def V23 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 30 | 1 => 30 | 2 => 30 | 3 => 1 | 4 => 1 | _ => 30
def Q_V23 : List PolyTermN :=
[
  ((0, 3, 3), 15), ((0, 3, 4), 17), ((0, 3, 5), 14), ((0, 3, 6), 16), ((0, 4, 2), 24),
  ((0, 4, 3), 14), ((0, 4, 5), 17), ((0, 4, 6), 7), ((0, 5, 1), 9), ((0, 5, 3), 17),
  ((0, 5, 4), 14), ((0, 5, 6), 22), ((0, 6, 0), 14), ((0, 6, 3), 15), ((0, 6, 4), 24),
  ((0, 6, 5), 9), ((1, 2, 3), 24), ((1, 2, 4), 21), ((1, 2, 5), 10), ((1, 2, 6), 7),
  ((1, 3, 2), 24), ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 1), 14),
  ((1, 4, 2), 21), ((1, 4, 3), 19), ((1, 4, 4), 8), ((1, 4, 5), 21), ((1, 4, 6), 10),
  ((1, 5, 0), 22), ((1, 5, 1), 16), ((1, 5, 2), 1), ((1, 5, 3), 14), ((1, 5, 4), 30),
  ((1, 5, 5), 23), ((1, 5, 6), 18), ((1, 6, 0), 18), ((1, 6, 2), 10), ((1, 6, 3), 14),
  ((1, 6, 4), 7), ((1, 6, 5), 13), ((2, 1, 3), 24), ((2, 1, 4), 21), ((2, 1, 5), 10),
  ((2, 1, 6), 7), ((2, 3, 1), 24), ((2, 3, 4), 4), ((2, 3, 5), 20), ((2, 3, 6), 14),
  ((2, 4, 0), 7), ((2, 4, 1), 21), ((2, 4, 3), 19), ((2, 4, 4), 12), ((2, 4, 5), 10),
  ((2, 4, 6), 24), ((2, 5, 0), 8), ((2, 5, 1), 10), ((2, 5, 2), 22), ((2, 5, 3), 20),
  ((2, 5, 4), 10), ((2, 5, 5), 23), ((2, 6, 0), 14), ((2, 6, 1), 10), ((2, 6, 3), 14),
  ((2, 6, 4), 24), ((3, 1, 2), 24), ((3, 1, 4), 4), ((3, 1, 5), 20), ((3, 1, 6), 14),
  ((3, 2, 1), 7), ((3, 2, 4), 27), ((3, 2, 5), 11), ((3, 2, 6), 17), ((3, 3, 0), 15),
  ((3, 4, 0), 17), ((3, 4, 1), 27), ((3, 4, 2), 4), ((3, 5, 0), 14), ((3, 5, 1), 11),
  ((3, 5, 2), 20), ((3, 6, 0), 16), ((3, 6, 1), 17), ((3, 6, 2), 14), ((4, 0, 2), 21),
  ((4, 0, 3), 3), ((4, 0, 4), 27), ((4, 0, 5), 8), ((4, 0, 6), 3), ((4, 1, 1), 14),
  ((4, 1, 2), 21), ((4, 1, 3), 19), ((4, 1, 4), 8), ((4, 1, 5), 21), ((4, 1, 6), 10),
  ((4, 2, 0), 10), ((4, 2, 1), 10), ((4, 2, 3), 20), ((4, 2, 4), 7), ((4, 2, 5), 1),
  ((4, 2, 6), 7), ((4, 3, 0), 17), ((4, 3, 1), 4), ((4, 3, 2), 4), ((4, 3, 4), 23),
  ((4, 3, 5), 28), ((4, 4, 0), 12), ((4, 4, 1), 15), ((4, 4, 2), 19), ((4, 4, 3), 24),
  ((4, 4, 4), 23), ((4, 5, 0), 9), ((4, 5, 1), 23), ((4, 5, 2), 19), ((4, 5, 3), 28),
  ((4, 6, 0), 7), ((4, 6, 1), 7), ((4, 6, 2), 24), ((5, 0, 1), 8), ((5, 0, 2), 8),
  ((5, 0, 3), 19), ((5, 0, 4), 9), ((5, 0, 5), 8), ((5, 0, 6), 10), ((5, 1, 0), 18),
  ((5, 1, 1), 16), ((5, 1, 2), 1), ((5, 1, 3), 20), ((5, 1, 4), 21), ((5, 1, 5), 8),
  ((5, 1, 6), 18), ((5, 2, 0), 30), ((5, 2, 1), 21), ((5, 2, 2), 27), ((5, 2, 3), 2),
  ((5, 2, 4), 12), ((5, 2, 5), 1), ((5, 3, 0), 29), ((5, 3, 1), 2), ((5, 3, 2), 2),
  ((5, 3, 3), 24), ((5, 3, 4), 22), ((5, 4, 0), 11), ((5, 4, 1), 30), ((5, 4, 2), 1),
  ((5, 4, 3), 3), ((5, 5, 0), 23), ((5, 5, 1), 16), ((5, 5, 2), 23), ((5, 6, 0), 22),
  ((6, 0, 0), 20), ((6, 0, 1), 10), ((6, 0, 2), 20), ((6, 0, 3), 1), ((6, 0, 4), 11),
  ((6, 0, 5), 26), ((6, 0, 6), 19), ((6, 1, 0), 8), ((6, 1, 2), 1), ((6, 1, 3), 20),
  ((6, 1, 4), 10), ((6, 1, 5), 23), ((6, 2, 1), 24), ((6, 2, 3), 14), ((6, 2, 4), 24),
  ((6, 3, 0), 12), ((6, 3, 1), 20), ((6, 3, 2), 14), ((6, 4, 0), 10), ((6, 4, 1), 21),
  ((6, 4, 2), 24), ((6, 5, 0), 9)
]
theorem linComb_V23_eq : linCombPolyN V23 PLit = Q_V23 := by decide +kernel

def V24 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 1
def Q_V24 : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 4, 1), 24),
  ((1, 4, 3), 4), ((1, 4, 4), 27), ((1, 4, 6), 7), ((1, 5, 0), 20), ((1, 5, 1), 23),
  ((1, 5, 2), 20), ((1, 5, 3), 14), ((1, 5, 4), 21), ((1, 5, 5), 4), ((1, 5, 6), 22),
  ((1, 6, 0), 22), ((1, 6, 2), 14), ((1, 6, 3), 17), ((1, 6, 5), 9), ((3, 0, 3), 8),
  ((3, 0, 4), 7), ((3, 0, 5), 24), ((3, 0, 6), 23), ((4, 0, 2), 12), ((4, 0, 3), 7),
  ((4, 0, 5), 24), ((4, 0, 6), 19), ((4, 2, 0), 19), ((4, 2, 3), 27), ((4, 2, 4), 6),
  ((4, 2, 5), 10), ((4, 4, 0), 29), ((4, 4, 1), 4), ((4, 4, 3), 27), ((4, 4, 4), 2),
  ((4, 5, 0), 14), ((4, 5, 1), 20), ((4, 5, 2), 11), ((4, 5, 3), 17), ((5, 0, 1), 29),
  ((5, 0, 3), 10), ((5, 0, 4), 21), ((5, 0, 6), 2), ((5, 1, 0), 22), ((5, 1, 3), 28),
  ((5, 1, 4), 20), ((5, 1, 5), 23), ((5, 2, 0), 4), ((5, 2, 2), 11), ((5, 2, 3), 20),
  ((5, 2, 5), 27), ((5, 3, 0), 28), ((5, 3, 1), 6), ((5, 3, 3), 25), ((5, 3, 4), 3),
  ((5, 4, 0), 17), ((5, 4, 1), 11), ((5, 4, 2), 20), ((5, 4, 3), 14), ((6, 0, 0), 7),
  ((6, 0, 1), 13), ((6, 0, 2), 14), ((6, 0, 3), 24), ((6, 0, 4), 12), ((6, 0, 5), 20),
  ((6, 0, 6), 3), ((6, 1, 0), 18), ((6, 1, 2), 3), ((6, 1, 3), 28), ((6, 1, 5), 13),
  ((6, 2, 0), 24), ((6, 2, 1), 14), ((6, 2, 3), 17), ((6, 2, 4), 7)
]
theorem linComb_V24_eq : linCombPolyN V24 PLit = Q_V24 := by decide +kernel

def V25 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 30 | 2 => 30 | 3 => 1 | 4 => 1 | _ => 1
def Q_V25 : List PolyTermN :=
[
  ((0, 3, 3), 15), ((0, 3, 4), 17), ((0, 3, 5), 14), ((0, 3, 6), 16), ((0, 4, 2), 24),
  ((0, 4, 3), 14), ((0, 4, 5), 17), ((0, 4, 6), 7), ((0, 5, 1), 9), ((0, 5, 3), 17),
  ((0, 5, 4), 14), ((0, 5, 6), 22), ((0, 6, 0), 14), ((0, 6, 3), 15), ((0, 6, 4), 24),
  ((0, 6, 5), 9), ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24),
  ((1, 3, 2), 24), ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 2), 21),
  ((1, 4, 3), 27), ((1, 4, 5), 21), ((1, 4, 6), 24), ((1, 5, 2), 10), ((1, 5, 3), 11),
  ((1, 5, 4), 10), ((1, 6, 2), 7), ((1, 6, 3), 17), ((1, 6, 4), 7), ((2, 1, 3), 24),
  ((2, 1, 4), 21), ((2, 1, 5), 10), ((2, 1, 6), 7), ((2, 3, 1), 24), ((2, 3, 4), 4),
  ((2, 3, 5), 20), ((2, 3, 6), 14), ((2, 4, 0), 7), ((2, 4, 1), 21), ((2, 4, 3), 19),
  ((2, 4, 4), 12), ((2, 4, 5), 10), ((2, 4, 6), 24), ((2, 5, 0), 8), ((2, 5, 1), 10),
  ((2, 5, 2), 22), ((2, 5, 3), 20), ((2, 5, 4), 10), ((2, 5, 5), 23), ((2, 6, 0), 14),
  ((2, 6, 1), 10), ((2, 6, 3), 14), ((2, 6, 4), 24), ((3, 1, 2), 24), ((3, 1, 4), 4),
  ((3, 1, 5), 20), ((3, 1, 6), 14), ((3, 2, 1), 24), ((3, 2, 4), 4), ((3, 2, 5), 20),
  ((3, 2, 6), 14), ((3, 3, 0), 15), ((3, 4, 0), 14), ((3, 4, 1), 4), ((3, 4, 2), 19),
  ((3, 4, 4), 8), ((3, 4, 5), 3), ((3, 5, 0), 20), ((3, 5, 1), 14), ((3, 5, 2), 2),
  ((3, 5, 3), 12), ((3, 5, 4), 28), ((3, 6, 0), 13), ((3, 6, 1), 20), ((3, 6, 2), 14),
  ((4, 0, 2), 7), ((4, 0, 4), 27), ((4, 0, 5), 11), ((4, 0, 6), 17), ((4, 1, 1), 28),
  ((4, 1, 2), 21), ((4, 1, 3), 19), ((4, 1, 5), 12), ((4, 1, 6), 13), ((4, 2, 0), 24),
  ((4, 2, 1), 21), ((4, 2, 3), 27), ((4, 2, 5), 21), ((4, 2, 6), 24), ((4, 3, 0), 23),
  ((4, 3, 1), 19), ((4, 3, 2), 5), ((4, 3, 4), 7), ((4, 3, 5), 22), ((4, 4, 0), 12),
  ((4, 4, 2), 26), ((4, 4, 3), 1), ((4, 4, 4), 23), ((4, 5, 0), 17), ((4, 5, 1), 21),
  ((4, 5, 2), 10), ((4, 6, 0), 10), ((4, 6, 1), 4), ((4, 6, 2), 24), ((5, 0, 1), 4),
  ((5, 0, 2), 8), ((5, 0, 3), 25), ((5, 0, 4), 17), ((5, 0, 5), 16), ((5, 0, 6), 23),
  ((5, 1, 0), 13), ((5, 1, 1), 1), ((5, 1, 2), 1), ((5, 1, 3), 2), ((5, 1, 4), 8),
  ((5, 1, 5), 23), ((5, 1, 6), 23), ((5, 2, 0), 30), ((5, 2, 1), 1), ((5, 2, 2), 27),
  ((5, 2, 3), 11), ((5, 2, 4), 23), ((5, 2, 5), 1), ((5, 3, 0), 17), ((5, 3, 1), 20),
  ((5, 3, 2), 2), ((5, 3, 3), 12), ((5, 3, 4), 28), ((5, 4, 0), 23), ((5, 4, 1), 12),
  ((5, 4, 2), 10), ((5, 5, 0), 15), ((5, 5, 1), 24), ((5, 5, 2), 23), ((5, 6, 0), 9),
  ((5, 6, 1), 13), ((6, 0, 0), 20), ((6, 0, 1), 23), ((6, 0, 2), 17), ((6, 0, 3), 4),
  ((6, 0, 4), 11), ((6, 0, 5), 13), ((6, 0, 6), 19), ((6, 1, 0), 13), ((6, 1, 2), 7),
  ((6, 1, 3), 14), ((6, 1, 4), 10), ((6, 1, 5), 18), ((6, 2, 0), 3), ((6, 2, 1), 4),
  ((6, 2, 3), 17), ((6, 2, 4), 7), ((6, 3, 0), 12), ((6, 3, 1), 20), ((6, 3, 2), 14),
  ((6, 4, 0), 24), ((6, 4, 1), 7), ((6, 4, 2), 24), ((6, 5, 0), 22), ((6, 5, 1), 18)
]
theorem linComb_V25_eq : linCombPolyN V25 PLit = Q_V25 := by decide +kernel

def V26 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 1
def Q_V26 : List PolyTermN :=
[
  ((1, 2, 3), 7), ((1, 2, 4), 10), ((1, 2, 5), 21), ((1, 2, 6), 24), ((1, 4, 1), 24),
  ((1, 4, 3), 4), ((1, 4, 4), 27), ((1, 4, 6), 7), ((1, 5, 0), 20), ((1, 5, 1), 23),
  ((1, 5, 2), 20), ((1, 5, 3), 14), ((1, 5, 4), 21), ((1, 5, 5), 4), ((1, 5, 6), 22),
  ((1, 6, 0), 22), ((1, 6, 2), 14), ((1, 6, 3), 17), ((1, 6, 5), 9), ((3, 2, 1), 24),
  ((3, 2, 4), 4), ((3, 2, 5), 20), ((3, 2, 6), 14), ((3, 4, 0), 14), ((3, 4, 1), 4),
  ((3, 4, 2), 23), ((3, 4, 4), 4), ((3, 4, 5), 17), ((3, 5, 0), 3), ((3, 5, 1), 17),
  ((3, 5, 2), 22), ((3, 5, 3), 6), ((3, 5, 4), 14), ((3, 6, 0), 14), ((3, 6, 1), 17),
  ((4, 0, 2), 24), ((4, 0, 3), 14), ((4, 0, 5), 17), ((4, 0, 6), 7), ((4, 1, 1), 7),
  ((4, 1, 4), 27), ((4, 1, 5), 11), ((4, 1, 6), 17), ((4, 2, 0), 7), ((4, 2, 1), 21),
  ((4, 2, 3), 19), ((4, 2, 4), 12), ((4, 2, 5), 10), ((4, 2, 6), 24), ((4, 3, 0), 3),
  ((4, 3, 1), 23), ((4, 3, 2), 16), ((4, 3, 4), 23), ((4, 3, 5), 28), ((4, 4, 1), 8),
  ((4, 4, 2), 19), ((4, 4, 3), 4), ((4, 5, 0), 4), ((4, 5, 1), 30), ((4, 5, 2), 11),
  ((4, 5, 3), 17), ((4, 6, 0), 17), ((4, 6, 1), 14), ((5, 0, 1), 29), ((5, 0, 3), 3),
  ((5, 0, 4), 4), ((5, 0, 5), 4), ((5, 0, 6), 22), ((5, 1, 0), 13), ((5, 1, 1), 8),
  ((5, 1, 3), 22), ((5, 1, 4), 9), ((5, 1, 5), 23), ((5, 1, 6), 18), ((5, 2, 1), 21),
  ((5, 2, 3), 20), ((5, 2, 4), 21), ((5, 3, 0), 25), ((5, 3, 1), 9), ((5, 3, 3), 25),
  ((5, 3, 4), 3), ((5, 4, 0), 6), ((5, 4, 1), 22), ((5, 4, 2), 20), ((5, 4, 3), 14),
  ((5, 5, 0), 27), ((5, 5, 1), 4), ((5, 6, 0), 9), ((5, 6, 1), 22), ((6, 0, 1), 22),
  ((6, 0, 2), 14), ((6, 0, 3), 17), ((6, 0, 5), 9), ((6, 1, 0), 18), ((6, 1, 2), 3),
  ((6, 1, 3), 28), ((6, 1, 5), 13), ((6, 2, 0), 17), ((6, 2, 1), 21), ((6, 2, 3), 17),
  ((6, 2, 4), 7), ((6, 4, 0), 7), ((6, 4, 1), 24), ((6, 5, 0), 22), ((6, 5, 1), 9)
]
theorem linComb_V26_eq : linCombPolyN V26 PLit = Q_V26 := by decide +kernel

def V27 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 30 | 4 => 0 | _ => 0
def Q_V27 : List PolyTermN :=
[
  ((0, 3, 3), 8), ((0, 3, 4), 7), ((0, 3, 5), 24), ((0, 3, 6), 23), ((0, 4, 2), 19),
  ((0, 4, 3), 24), ((0, 4, 5), 7), ((0, 4, 6), 12), ((0, 5, 1), 11), ((0, 5, 3), 7),
  ((0, 5, 4), 24), ((0, 5, 6), 20), ((0, 6, 0), 24), ((0, 6, 3), 8), ((0, 6, 4), 19),
  ((0, 6, 5), 11), ((2, 1, 3), 7), ((2, 1, 4), 10), ((2, 1, 5), 21), ((2, 1, 6), 24),
  ((2, 4, 0), 12), ((2, 4, 3), 4), ((2, 4, 4), 25), ((2, 4, 5), 21), ((2, 5, 0), 27),
  ((2, 5, 2), 20), ((2, 5, 3), 11), ((2, 5, 5), 4), ((2, 6, 0), 24), ((2, 6, 1), 14),
  ((2, 6, 3), 17), ((2, 6, 4), 7), ((3, 1, 2), 7), ((3, 1, 4), 27), ((3, 1, 5), 11),
  ((3, 1, 6), 17), ((3, 3, 0), 8), ((3, 4, 0), 24), ((3, 4, 2), 4), ((3, 4, 4), 27),
  ((3, 4, 5), 14), ((3, 5, 0), 21), ((3, 5, 1), 3), ((3, 5, 2), 20), ((3, 5, 3), 25),
  ((3, 5, 4), 17), ((3, 6, 0), 9), ((3, 6, 1), 28), ((3, 6, 2), 17), ((4, 0, 2), 5),
  ((4, 0, 3), 14), ((4, 0, 4), 2), ((4, 0, 5), 27), ((4, 0, 6), 14), ((4, 1, 1), 17),
  ((4, 1, 2), 10), ((4, 1, 3), 12), ((4, 1, 4), 23), ((4, 1, 5), 10), ((4, 1, 6), 21),
  ((4, 2, 0), 26), ((4, 2, 3), 23), ((4, 2, 4), 12), ((4, 2, 5), 20), ((4, 3, 0), 21),
  ((4, 3, 2), 23), ((4, 3, 4), 8), ((4, 3, 5), 3), ((4, 4, 0), 25), ((4, 4, 1), 8),
  ((4, 4, 2), 6), ((4, 4, 3), 19), ((4, 4, 4), 4), ((4, 5, 0), 21), ((4, 5, 1), 20),
  ((4, 5, 2), 11), ((4, 5, 3), 17), ((4, 6, 0), 19), ((4, 6, 1), 17), ((4, 6, 2), 7),
  ((5, 0, 1), 27), ((5, 0, 2), 27), ((5, 0, 3), 6), ((5, 0, 4), 11), ((5, 0, 5), 27),
  ((5, 0, 6), 26), ((5, 1, 0), 11), ((5, 1, 1), 15), ((5, 1, 2), 30), ((5, 1, 3), 14),
  ((5, 1, 4), 21), ((5, 1, 6), 13), ((5, 2, 0), 16), ((5, 2, 2), 2), ((5, 2, 3), 9),
  ((5, 2, 4), 20), ((5, 2, 5), 15), ((5, 3, 0), 4), ((5, 3, 1), 6), ((5, 3, 3), 25),
  ((5, 3, 4), 3), ((5, 4, 2), 10), ((5, 4, 3), 14), ((5, 5, 0), 4), ((5, 5, 1), 23),
  ((5, 5, 2), 4), ((5, 6, 0), 20), ((6, 0, 0), 21), ((6, 0, 1), 26), ((6, 0, 2), 21),
  ((6, 0, 3), 15), ((6, 0, 4), 10), ((6, 0, 5), 18), ((6, 0, 6), 6), ((6, 1, 0), 18),
  ((6, 1, 2), 10), ((6, 1, 3), 14), ((6, 1, 4), 7), ((6, 1, 5), 13), ((6, 3, 0), 8),
  ((6, 4, 0), 19), ((6, 5, 0), 11)
]
theorem linComb_V27_eq : linCombPolyN V27 PLit = Q_V27 := by decide +kernel

def V28 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 30 | _ => 0
def Q_V28 : List PolyTermN :=
[
  ((0, 3, 3), 8), ((0, 3, 4), 7), ((0, 3, 5), 24), ((0, 3, 6), 23), ((0, 4, 2), 19),
  ((0, 4, 3), 24), ((0, 4, 5), 7), ((0, 4, 6), 12), ((0, 5, 1), 11), ((0, 5, 3), 7),
  ((0, 5, 4), 24), ((0, 5, 6), 20), ((0, 6, 0), 24), ((0, 6, 3), 8), ((0, 6, 4), 19),
  ((0, 6, 5), 11), ((1, 3, 2), 7), ((1, 3, 4), 27), ((1, 3, 5), 11), ((1, 3, 6), 17),
  ((1, 4, 1), 24), ((1, 4, 2), 10), ((1, 4, 3), 8), ((1, 4, 4), 27), ((1, 4, 5), 10),
  ((1, 4, 6), 14), ((1, 5, 0), 20), ((1, 5, 1), 23), ((1, 5, 2), 10), ((1, 5, 3), 3),
  ((1, 5, 4), 11), ((1, 5, 5), 4), ((1, 5, 6), 22), ((1, 6, 0), 22), ((1, 6, 2), 7),
  ((1, 6, 4), 24), ((1, 6, 5), 9), ((2, 3, 1), 7), ((2, 3, 4), 27), ((2, 3, 5), 11),
  ((2, 3, 6), 17), ((2, 4, 0), 12), ((2, 4, 1), 10), ((2, 4, 3), 8), ((2, 4, 4), 25),
  ((2, 4, 6), 7), ((2, 5, 0), 27), ((2, 5, 1), 21), ((2, 5, 2), 20), ((2, 5, 4), 21),
  ((2, 5, 5), 4), ((2, 6, 0), 24), ((2, 6, 1), 7), ((3, 3, 0), 8), ((3, 4, 0), 7),
  ((3, 5, 0), 24), ((3, 6, 0), 23), ((4, 0, 2), 12), ((4, 0, 4), 2), ((4, 0, 5), 10),
  ((4, 0, 6), 7), ((4, 1, 1), 24), ((4, 1, 4), 4), ((4, 1, 5), 20), ((4, 1, 6), 14),
  ((4, 2, 0), 19), ((4, 3, 0), 21), ((4, 3, 1), 4), ((4, 3, 2), 19), ((4, 3, 4), 8),
  ((4, 3, 5), 3), ((4, 4, 0), 25), ((4, 4, 2), 18), ((4, 4, 3), 15), ((4, 4, 4), 4),
  ((4, 5, 0), 28), ((4, 5, 1), 20), ((4, 5, 2), 21), ((4, 6, 0), 19), ((4, 6, 1), 24),
  ((5, 0, 1), 29), ((5, 0, 2), 27), ((5, 0, 3), 3), ((5, 0, 4), 7), ((5, 0, 5), 23),
  ((5, 0, 6), 4), ((5, 1, 0), 20), ((5, 1, 1), 23), ((5, 1, 3), 6), ((5, 1, 4), 11),
  ((5, 1, 6), 13), ((5, 2, 0), 16), ((5, 2, 1), 20), ((5, 2, 2), 2), ((5, 2, 4), 9),
  ((5, 2, 5), 15), ((5, 3, 0), 4), ((5, 3, 1), 14), ((5, 3, 2), 29), ((5, 3, 3), 19),
  ((5, 3, 4), 3), ((5, 4, 0), 14), ((5, 4, 1), 10), ((5, 5, 0), 8), ((5, 5, 1), 19),
  ((5, 5, 2), 4), ((5, 6, 0), 11), ((5, 6, 1), 9), ((6, 0, 0), 21), ((6, 0, 1), 4),
  ((6, 0, 2), 7), ((6, 0, 3), 29), ((6, 0, 4), 10), ((6, 0, 5), 9), ((6, 0, 6), 6),
  ((6, 1, 0), 18), ((6, 1, 2), 17), ((6, 1, 4), 14), ((6, 1, 5), 13), ((6, 2, 0), 14),
  ((6, 2, 1), 17), ((6, 3, 0), 11), ((6, 3, 1), 11), ((6, 3, 2), 17), ((6, 4, 0), 26),
  ((6, 4, 1), 17), ((6, 4, 2), 7), ((6, 5, 0), 20), ((6, 5, 1), 22)
]
theorem linComb_V28_eq : linCombPolyN V28 PLit = Q_V28 := by decide +kernel

def V29 : Fin 6 → ℕ := fun p : Fin 6 => match p.val with | 0 => 30 | 1 => 1 | 2 => 30 | 3 => 30 | 4 => 1 | _ => 30
def Q_V29 : List PolyTermN :=
[
  ((1, 2, 3), 24), ((1, 2, 4), 21), ((1, 2, 5), 10), ((1, 2, 6), 7), ((1, 3, 2), 24),
  ((1, 3, 4), 4), ((1, 3, 5), 20), ((1, 3, 6), 14), ((1, 4, 1), 14), ((1, 4, 2), 21),
  ((1, 4, 3), 19), ((1, 4, 4), 8), ((1, 4, 5), 21), ((1, 4, 6), 10), ((1, 5, 0), 22),
  ((1, 5, 1), 16), ((1, 5, 2), 1), ((1, 5, 3), 14), ((1, 5, 4), 30), ((1, 5, 5), 23),
  ((1, 5, 6), 18), ((1, 6, 0), 18), ((1, 6, 2), 10), ((1, 6, 3), 14), ((1, 6, 4), 7),
  ((1, 6, 5), 13), ((2, 1, 3), 7), ((2, 1, 4), 10), ((2, 1, 5), 21), ((2, 1, 6), 24),
  ((2, 3, 1), 24), ((2, 3, 4), 4), ((2, 3, 5), 20), ((2, 3, 6), 14), ((2, 4, 1), 21),
  ((2, 4, 3), 27), ((2, 4, 5), 21), ((2, 4, 6), 24), ((2, 5, 1), 10), ((2, 5, 3), 11),
  ((2, 5, 4), 10), ((2, 6, 1), 7), ((2, 6, 3), 17), ((2, 6, 4), 7), ((3, 1, 2), 7),
  ((3, 1, 4), 27), ((3, 1, 5), 11), ((3, 1, 6), 17), ((3, 2, 1), 7), ((3, 2, 4), 27),
  ((3, 2, 5), 11), ((3, 2, 6), 17), ((3, 4, 0), 3), ((3, 4, 1), 27), ((3, 4, 2), 12),
  ((3, 4, 4), 23), ((3, 4, 5), 28), ((3, 5, 0), 25), ((3, 5, 1), 17), ((3, 5, 2), 29),
  ((3, 5, 3), 19), ((3, 5, 4), 3), ((3, 6, 0), 3), ((3, 6, 1), 11), ((3, 6, 2), 17),
  ((4, 1, 1), 17), ((4, 1, 2), 10), ((4, 1, 3), 12), ((4, 1, 4), 23), ((4, 1, 5), 10),
  ((4, 1, 6), 21), ((4, 2, 1), 10), ((4, 2, 3), 4), ((4, 2, 5), 10), ((4, 2, 6), 7),
  ((4, 3, 0), 28), ((4, 3, 1), 4), ((4, 3, 2), 19), ((4, 3, 4), 8), ((4, 3, 5), 3),
  ((4, 5, 0), 20), ((4, 5, 1), 1), ((4, 5, 2), 10), ((4, 6, 0), 14), ((4, 6, 1), 10),
  ((4, 6, 2), 7), ((5, 1, 0), 9), ((5, 1, 1), 15), ((5, 1, 2), 30), ((5, 1, 3), 17),
  ((5, 1, 4), 1), ((5, 1, 5), 8), ((5, 1, 6), 13), ((5, 2, 1), 21), ((5, 2, 3), 20),
  ((5, 2, 4), 21), ((5, 3, 0), 6), ((5, 3, 1), 14), ((5, 3, 2), 2), ((5, 3, 3), 12),
  ((5, 3, 4), 28), ((5, 4, 0), 11), ((5, 4, 1), 30), ((5, 4, 2), 21), ((6, 1, 0), 13),
  ((6, 1, 2), 21), ((6, 1, 3), 17), ((6, 1, 4), 24), ((6, 1, 5), 18), ((6, 2, 1), 24),
  ((6, 2, 3), 14), ((6, 2, 4), 24), ((6, 3, 0), 28), ((6, 3, 1), 20), ((6, 3, 2), 14),
  ((6, 4, 0), 17), ((6, 4, 1), 21), ((6, 4, 2), 24)
]
theorem linComb_V29_eq : linCombPolyN V29 PLit = Q_V29 := by decide +kernel

end FindStat494
