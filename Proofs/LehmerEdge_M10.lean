import Proofs.LehmerEdge_Mask101

/-!
Length 10: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_10 : capOK 10 528 = true := by decide +kernel

theorem upto101_10_46 : allLt 46 (test101 10) = true := by
  decide +kernel
theorem test101_10_46 : allLt 9 (fun i => test101 10 (46 + i)) = true := by
  decide +kernel
theorem upto101_10_55 : allLt 55 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_46 test101_10_46
theorem test101_10_55 : allLt 16 (fun i => test101 10 (55 + i)) = true := by
  decide +kernel
theorem upto101_10_71 : allLt 71 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_55 test101_10_55
theorem test101_10_71 : allLt 8 (fun i => test101 10 (71 + i)) = true := by
  decide +kernel
theorem upto101_10_79 : allLt 79 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_71 test101_10_71
theorem test101_10_79 : allLt 8 (fun i => test101 10 (79 + i)) = true := by
  decide +kernel
theorem upto101_10_87 : allLt 87 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_79 test101_10_79
theorem test101_10_87 : allLt 8 (fun i => test101 10 (87 + i)) = true := by
  decide +kernel
theorem upto101_10_95 : allLt 95 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_87 test101_10_87
theorem test101_10_95 : allLt 8 (fun i => test101 10 (95 + i)) = true := by
  decide +kernel
theorem upto101_10_103 : allLt 103 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_95 test101_10_95
theorem test101_10_103 : allLt 8 (fun i => test101 10 (103 + i)) = true := by
  decide +kernel
theorem upto101_10_111 : allLt 111 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_103 test101_10_103
theorem test101_10_111 : allLt 8 (fun i => test101 10 (111 + i)) = true := by
  decide +kernel
theorem upto101_10_119 : allLt 119 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_111 test101_10_111
theorem test101_10_119 : allLt 4 (fun i => test101 10 (119 + i)) = true := by
  decide +kernel
theorem upto101_10_123 : allLt 123 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_119 test101_10_119
theorem test101_10_123 : allLt 4 (fun i => test101 10 (123 + i)) = true := by
  decide +kernel
theorem upto101_10_127 : allLt 127 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_123 test101_10_123
theorem test101_10_127 : allLt 4 (fun i => test101 10 (127 + i)) = true := by
  decide +kernel
theorem upto101_10_131 : allLt 131 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_127 test101_10_127
theorem test101_10_131 : allLt 4 (fun i => test101 10 (131 + i)) = true := by
  decide +kernel
theorem upto101_10_135 : allLt 135 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_131 test101_10_131
theorem test101_10_135 : allLt 4 (fun i => test101 10 (135 + i)) = true := by
  decide +kernel
theorem upto101_10_139 : allLt 139 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_135 test101_10_135
theorem test101_10_139 : allLt 4 (fun i => test101 10 (139 + i)) = true := by
  decide +kernel
theorem upto101_10_143 : allLt 143 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_139 test101_10_139
theorem test101_10_143 : allLt 4 (fun i => test101 10 (143 + i)) = true := by
  decide +kernel
theorem upto101_10_147 : allLt 147 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_143 test101_10_143
theorem test101_10_147 : allLt 4 (fun i => test101 10 (147 + i)) = true := by
  decide +kernel
theorem upto101_10_151 : allLt 151 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_147 test101_10_147
theorem test101_10_151 : allLt 4 (fun i => test101 10 (151 + i)) = true := by
  decide +kernel
theorem upto101_10_155 : allLt 155 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_151 test101_10_151
theorem test101_10_155 : allLt 4 (fun i => test101 10 (155 + i)) = true := by
  decide +kernel
theorem upto101_10_159 : allLt 159 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_155 test101_10_155
theorem test101_10_159 : allLt 4 (fun i => test101 10 (159 + i)) = true := by
  decide +kernel
theorem upto101_10_163 : allLt 163 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_159 test101_10_159
theorem test101_10_163 : allLt 4 (fun i => test101 10 (163 + i)) = true := by
  decide +kernel
theorem upto101_10_167 : allLt 167 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_163 test101_10_163
theorem test101_10_167 : allLt 4 (fun i => test101 10 (167 + i)) = true := by
  decide +kernel
theorem upto101_10_171 : allLt 171 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_167 test101_10_167
theorem test101_10_171 : allLt 4 (fun i => test101 10 (171 + i)) = true := by
  decide +kernel
theorem upto101_10_175 : allLt 175 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_171 test101_10_171
theorem test101_10_175 : allLt 4 (fun i => test101 10 (175 + i)) = true := by
  decide +kernel
theorem upto101_10_179 : allLt 179 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_175 test101_10_175
theorem test101_10_179 : allLt 4 (fun i => test101 10 (179 + i)) = true := by
  decide +kernel
theorem upto101_10_183 : allLt 183 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_179 test101_10_179
theorem test101_10_183 : allLt 4 (fun i => test101 10 (183 + i)) = true := by
  decide +kernel
theorem upto101_10_187 : allLt 187 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_183 test101_10_183
theorem test101_10_187 : allLt 8 (fun i => test101 10 (187 + i)) = true := by
  decide +kernel
theorem upto101_10_195 : allLt 195 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_187 test101_10_187
theorem test101_10_195 : allLt 12 (fun i => test101 10 (195 + i)) = true := by
  decide +kernel
theorem upto101_10_207 : allLt 207 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_195 test101_10_195
theorem test101_10_207 : allLt 12 (fun i => test101 10 (207 + i)) = true := by
  decide +kernel
theorem upto101_10_219 : allLt 219 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_207 test101_10_207
theorem test101_10_219 : allLt 12 (fun i => test101 10 (219 + i)) = true := by
  decide +kernel
theorem upto101_10_231 : allLt 231 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_219 test101_10_219
theorem test101_10_231 : allLt 12 (fun i => test101 10 (231 + i)) = true := by
  decide +kernel
theorem upto101_10_243 : allLt 243 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_231 test101_10_231
theorem test101_10_243 : allLt 8 (fun i => test101 10 (243 + i)) = true := by
  decide +kernel
theorem upto101_10_251 : allLt 251 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_243 test101_10_243
theorem test101_10_251 : allLt 6 (fun i => test101 10 (251 + i)) = true := by
  decide +kernel
theorem upto101_10_257 : allLt 257 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_251 test101_10_251
theorem test101_10_257 : allLt 6 (fun i => test101 10 (257 + i)) = true := by
  decide +kernel
theorem upto101_10_263 : allLt 263 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_257 test101_10_257
theorem test101_10_263 : allLt 6 (fun i => test101 10 (263 + i)) = true := by
  decide +kernel
theorem upto101_10_269 : allLt 269 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_263 test101_10_263
theorem test101_10_269 : allLt 6 (fun i => test101 10 (269 + i)) = true := by
  decide +kernel
theorem upto101_10_275 : allLt 275 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_269 test101_10_269
theorem test101_10_275 : allLt 6 (fun i => test101 10 (275 + i)) = true := by
  decide +kernel
theorem upto101_10_281 : allLt 281 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_275 test101_10_275
theorem test101_10_281 : allLt 6 (fun i => test101 10 (281 + i)) = true := by
  decide +kernel
theorem upto101_10_287 : allLt 287 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_281 test101_10_281
theorem test101_10_287 : allLt 6 (fun i => test101 10 (287 + i)) = true := by
  decide +kernel
theorem upto101_10_293 : allLt 293 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_287 test101_10_287
theorem test101_10_293 : allLt 6 (fun i => test101 10 (293 + i)) = true := by
  decide +kernel
theorem upto101_10_299 : allLt 299 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_293 test101_10_293
theorem test101_10_299 : allLt 6 (fun i => test101 10 (299 + i)) = true := by
  decide +kernel
theorem upto101_10_305 : allLt 305 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_299 test101_10_299
theorem test101_10_305 : allLt 6 (fun i => test101 10 (305 + i)) = true := by
  decide +kernel
theorem upto101_10_311 : allLt 311 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_305 test101_10_305
theorem test101_10_311 : allLt 6 (fun i => test101 10 (311 + i)) = true := by
  decide +kernel
theorem upto101_10_317 : allLt 317 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_311 test101_10_311
theorem test101_10_317 : allLt 6 (fun i => test101 10 (317 + i)) = true := by
  decide +kernel
theorem upto101_10_323 : allLt 323 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_317 test101_10_317
theorem test101_10_323 : allLt 6 (fun i => test101 10 (323 + i)) = true := by
  decide +kernel
theorem upto101_10_329 : allLt 329 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_323 test101_10_323
theorem test101_10_329 : allLt 6 (fun i => test101 10 (329 + i)) = true := by
  decide +kernel
theorem upto101_10_335 : allLt 335 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_329 test101_10_329
theorem test101_10_335 : allLt 6 (fun i => test101 10 (335 + i)) = true := by
  decide +kernel
theorem upto101_10_341 : allLt 341 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_335 test101_10_335
theorem test101_10_341 : allLt 6 (fun i => test101 10 (341 + i)) = true := by
  decide +kernel
theorem upto101_10_347 : allLt 347 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_341 test101_10_341
theorem test101_10_347 : allLt 6 (fun i => test101 10 (347 + i)) = true := by
  decide +kernel
theorem upto101_10_353 : allLt 353 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_347 test101_10_347
theorem test101_10_353 : allLt 12 (fun i => test101 10 (353 + i)) = true := by
  decide +kernel
theorem upto101_10_365 : allLt 365 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_353 test101_10_353
theorem test101_10_365 : allLt 13 (fun i => test101 10 (365 + i)) = true := by
  decide +kernel
theorem upto101_10_378 : allLt 378 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_365 test101_10_365
theorem test101_10_378 : allLt 13 (fun i => test101 10 (378 + i)) = true := by
  decide +kernel
theorem upto101_10_391 : allLt 391 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_378 test101_10_378
theorem test101_10_391 : allLt 13 (fun i => test101 10 (391 + i)) = true := by
  decide +kernel
theorem upto101_10_404 : allLt 404 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_391 test101_10_391
theorem test101_10_404 : allLt 13 (fun i => test101 10 (404 + i)) = true := by
  decide +kernel
theorem upto101_10_417 : allLt 417 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_404 test101_10_404
theorem test101_10_417 : allLt 13 (fun i => test101 10 (417 + i)) = true := by
  decide +kernel
theorem upto101_10_430 : allLt 430 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_417 test101_10_417
theorem test101_10_430 : allLt 13 (fun i => test101 10 (430 + i)) = true := by
  decide +kernel
theorem upto101_10_443 : allLt 443 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_430 test101_10_430
theorem test101_10_443 : allLt 13 (fun i => test101 10 (443 + i)) = true := by
  decide +kernel
theorem upto101_10_456 : allLt 456 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_443 test101_10_443
theorem test101_10_456 : allLt 13 (fun i => test101 10 (456 + i)) = true := by
  decide +kernel
theorem upto101_10_469 : allLt 469 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_456 test101_10_456
theorem test101_10_469 : allLt 13 (fun i => test101 10 (469 + i)) = true := by
  decide +kernel
theorem upto101_10_482 : allLt 482 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_469 test101_10_469
theorem test101_10_482 : allLt 13 (fun i => test101 10 (482 + i)) = true := by
  decide +kernel
theorem upto101_10_495 : allLt 495 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_482 test101_10_482
theorem test101_10_495 : allLt 13 (fun i => test101 10 (495 + i)) = true := by
  decide +kernel
theorem upto101_10_508 : allLt 508 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_495 test101_10_495
theorem test101_10_508 : allLt 13 (fun i => test101 10 (508 + i)) = true := by
  decide +kernel
theorem upto101_10_521 : allLt 521 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_508 test101_10_508
theorem test101_10_521 : allLt 8 (fun i => test101 10 (521 + i)) = true := by
  decide +kernel
theorem upto101_10_529 : allLt 529 (test101 10) = true :=
  allLt_glue _ rfl upto101_10_521 test101_10_521

theorem test101_10 : allLt (528 + 1) (test101 10) = true := upto101_10_529

theorem not_homomesic101_len_10 {m : ℕ} (pat : Equiv.Perm (Fin 10)) (adj : Fin (10 - 1) → Bool)
    (hb : ∀ i : Fin (10 - 1), i.1 + 3 < 10 → adj i = true)
    (hx : adj ⟨10 - 3, by omega⟩ = false) (hy : adj ⟨10 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (10 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 8) (by omega) (by decide) cap101_10 (by decide +kernel)
    (fun h => allLt_apply test101_10 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
