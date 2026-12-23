import Proofs.LehmerEdge_Mask101

/-!
Length 6: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_6 : capOK 6 554 = true := by decide +kernel

theorem upto101_6_15 : allLt 15 (test101 6) = true := by
  decide +kernel
theorem test101_6_15 : allLt 9 (fun i => test101 6 (15 + i)) = true := by
  decide +kernel
theorem upto101_6_24 : allLt 24 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_15 test101_6_15
theorem test101_6_24 : allLt 11 (fun i => test101 6 (24 + i)) = true := by
  decide +kernel
theorem upto101_6_35 : allLt 35 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_24 test101_6_24
theorem test101_6_35 : allLt 12 (fun i => test101 6 (35 + i)) = true := by
  decide +kernel
theorem upto101_6_47 : allLt 47 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_35 test101_6_35
theorem test101_6_47 : allLt 15 (fun i => test101 6 (47 + i)) = true := by
  decide +kernel
theorem upto101_6_62 : allLt 62 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_47 test101_6_47
theorem test101_6_62 : allLt 15 (fun i => test101 6 (62 + i)) = true := by
  decide +kernel
theorem upto101_6_77 : allLt 77 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_62 test101_6_62
theorem test101_6_77 : allLt 15 (fun i => test101 6 (77 + i)) = true := by
  decide +kernel
theorem upto101_6_92 : allLt 92 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_77 test101_6_77
theorem test101_6_92 : allLt 15 (fun i => test101 6 (92 + i)) = true := by
  decide +kernel
theorem upto101_6_107 : allLt 107 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_92 test101_6_92
theorem test101_6_107 : allLt 18 (fun i => test101 6 (107 + i)) = true := by
  decide +kernel
theorem upto101_6_125 : allLt 125 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_107 test101_6_107
theorem test101_6_125 : allLt 22 (fun i => test101 6 (125 + i)) = true := by
  decide +kernel
theorem upto101_6_147 : allLt 147 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_125 test101_6_125
theorem test101_6_147 : allLt 22 (fun i => test101 6 (147 + i)) = true := by
  decide +kernel
theorem upto101_6_169 : allLt 169 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_147 test101_6_147
theorem test101_6_169 : allLt 22 (fun i => test101 6 (169 + i)) = true := by
  decide +kernel
theorem upto101_6_191 : allLt 191 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_169 test101_6_169
theorem test101_6_191 : allLt 22 (fun i => test101 6 (191 + i)) = true := by
  decide +kernel
theorem upto101_6_213 : allLt 213 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_191 test101_6_191
theorem test101_6_213 : allLt 22 (fun i => test101 6 (213 + i)) = true := by
  decide +kernel
theorem upto101_6_235 : allLt 235 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_213 test101_6_213
theorem test101_6_235 : allLt 22 (fun i => test101 6 (235 + i)) = true := by
  decide +kernel
theorem upto101_6_257 : allLt 257 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_235 test101_6_235
theorem test101_6_257 : allLt 22 (fun i => test101 6 (257 + i)) = true := by
  decide +kernel
theorem upto101_6_279 : allLt 279 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_257 test101_6_257
theorem test101_6_279 : allLt 22 (fun i => test101 6 (279 + i)) = true := by
  decide +kernel
theorem upto101_6_301 : allLt 301 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_279 test101_6_279
theorem test101_6_301 : allLt 22 (fun i => test101 6 (301 + i)) = true := by
  decide +kernel
theorem upto101_6_323 : allLt 323 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_301 test101_6_301
theorem test101_6_323 : allLt 22 (fun i => test101 6 (323 + i)) = true := by
  decide +kernel
theorem upto101_6_345 : allLt 345 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_323 test101_6_323
theorem test101_6_345 : allLt 22 (fun i => test101 6 (345 + i)) = true := by
  decide +kernel
theorem upto101_6_367 : allLt 367 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_345 test101_6_345
theorem test101_6_367 : allLt 40 (fun i => test101 6 (367 + i)) = true := by
  decide +kernel
theorem upto101_6_407 : allLt 407 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_367 test101_6_367
theorem test101_6_407 : allLt 44 (fun i => test101 6 (407 + i)) = true := by
  decide +kernel
theorem upto101_6_451 : allLt 451 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_407 test101_6_407
theorem test101_6_451 : allLt 44 (fun i => test101 6 (451 + i)) = true := by
  decide +kernel
theorem upto101_6_495 : allLt 495 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_451 test101_6_451
theorem test101_6_495 : allLt 44 (fun i => test101 6 (495 + i)) = true := by
  decide +kernel
theorem upto101_6_539 : allLt 539 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_495 test101_6_495
theorem test101_6_539 : allLt 16 (fun i => test101 6 (539 + i)) = true := by
  decide +kernel
theorem upto101_6_555 : allLt 555 (test101 6) = true :=
  allLt_glue _ rfl upto101_6_539 test101_6_539

theorem test101_6 : allLt (554 + 1) (test101 6) = true := upto101_6_555

theorem not_homomesic101_len_6 {m : ℕ} (pat : Equiv.Perm (Fin 6)) (adj : Fin (6 - 1) → Bool)
    (hb : ∀ i : Fin (6 - 1), i.1 + 3 < 6 → adj i = true)
    (hx : adj ⟨6 - 3, by omega⟩ = false) (hy : adj ⟨6 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (6 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 4) (by omega) (by decide) cap101_6 (by decide +kernel)
    (fun h => allLt_apply test101_6 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
