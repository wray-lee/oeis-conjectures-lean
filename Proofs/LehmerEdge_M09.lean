import Proofs.LehmerEdge_Mask101

/-!
Length 9: the finite test for the mask `1 ⋯ 1 0 1`.
-/

set_option Elab.async false

namespace LehmerHomomesy

theorem cap101_9 : capOK 9 271 = true := by decide +kernel

theorem upto101_9_46 : allLt 46 (test101 9) = true := by
  decide +kernel
theorem test101_9_46 : allLt 12 (fun i => test101 9 (46 + i)) = true := by
  decide +kernel
theorem upto101_9_58 : allLt 58 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_46 test101_9_46
theorem test101_9_58 : allLt 4 (fun i => test101 9 (58 + i)) = true := by
  decide +kernel
theorem upto101_9_62 : allLt 62 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_58 test101_9_58
theorem test101_9_62 : allLt 8 (fun i => test101 9 (62 + i)) = true := by
  decide +kernel
theorem upto101_9_70 : allLt 70 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_62 test101_9_62
theorem test101_9_70 : allLt 4 (fun i => test101 9 (70 + i)) = true := by
  decide +kernel
theorem upto101_9_74 : allLt 74 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_70 test101_9_70
theorem test101_9_74 : allLt 4 (fun i => test101 9 (74 + i)) = true := by
  decide +kernel
theorem upto101_9_78 : allLt 78 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_74 test101_9_74
theorem test101_9_78 : allLt 4 (fun i => test101 9 (78 + i)) = true := by
  decide +kernel
theorem upto101_9_82 : allLt 82 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_78 test101_9_78
theorem test101_9_82 : allLt 4 (fun i => test101 9 (82 + i)) = true := by
  decide +kernel
theorem upto101_9_86 : allLt 86 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_82 test101_9_82
theorem test101_9_86 : allLt 4 (fun i => test101 9 (86 + i)) = true := by
  decide +kernel
theorem upto101_9_90 : allLt 90 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_86 test101_9_86
theorem test101_9_90 : allLt 8 (fun i => test101 9 (90 + i)) = true := by
  decide +kernel
theorem upto101_9_98 : allLt 98 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_90 test101_9_90
theorem test101_9_98 : allLt 8 (fun i => test101 9 (98 + i)) = true := by
  decide +kernel
theorem upto101_9_106 : allLt 106 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_98 test101_9_98
theorem test101_9_106 : allLt 8 (fun i => test101 9 (106 + i)) = true := by
  decide +kernel
theorem upto101_9_114 : allLt 114 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_106 test101_9_106
theorem test101_9_114 : allLt 6 (fun i => test101 9 (114 + i)) = true := by
  decide +kernel
theorem upto101_9_120 : allLt 120 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_114 test101_9_114
theorem test101_9_120 : allLt 4 (fun i => test101 9 (120 + i)) = true := by
  decide +kernel
theorem upto101_9_124 : allLt 124 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_120 test101_9_120
theorem test101_9_124 : allLt 4 (fun i => test101 9 (124 + i)) = true := by
  decide +kernel
theorem upto101_9_128 : allLt 128 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_124 test101_9_124
theorem test101_9_128 : allLt 4 (fun i => test101 9 (128 + i)) = true := by
  decide +kernel
theorem upto101_9_132 : allLt 132 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_128 test101_9_128
theorem test101_9_132 : allLt 4 (fun i => test101 9 (132 + i)) = true := by
  decide +kernel
theorem upto101_9_136 : allLt 136 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_132 test101_9_132
theorem test101_9_136 : allLt 4 (fun i => test101 9 (136 + i)) = true := by
  decide +kernel
theorem upto101_9_140 : allLt 140 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_136 test101_9_136
theorem test101_9_140 : allLt 4 (fun i => test101 9 (140 + i)) = true := by
  decide +kernel
theorem upto101_9_144 : allLt 144 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_140 test101_9_140
theorem test101_9_144 : allLt 4 (fun i => test101 9 (144 + i)) = true := by
  decide +kernel
theorem upto101_9_148 : allLt 148 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_144 test101_9_144
theorem test101_9_148 : allLt 4 (fun i => test101 9 (148 + i)) = true := by
  decide +kernel
theorem upto101_9_152 : allLt 152 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_148 test101_9_148
theorem test101_9_152 : allLt 4 (fun i => test101 9 (152 + i)) = true := by
  decide +kernel
theorem upto101_9_156 : allLt 156 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_152 test101_9_152
theorem test101_9_156 : allLt 4 (fun i => test101 9 (156 + i)) = true := by
  decide +kernel
theorem upto101_9_160 : allLt 160 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_156 test101_9_156
theorem test101_9_160 : allLt 4 (fun i => test101 9 (160 + i)) = true := by
  decide +kernel
theorem upto101_9_164 : allLt 164 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_160 test101_9_160
theorem test101_9_164 : allLt 4 (fun i => test101 9 (164 + i)) = true := by
  decide +kernel
theorem upto101_9_168 : allLt 168 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_164 test101_9_164
theorem test101_9_168 : allLt 6 (fun i => test101 9 (168 + i)) = true := by
  decide +kernel
theorem upto101_9_174 : allLt 174 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_168 test101_9_168
theorem test101_9_174 : allLt 6 (fun i => test101 9 (174 + i)) = true := by
  decide +kernel
theorem upto101_9_180 : allLt 180 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_174 test101_9_174
theorem test101_9_180 : allLt 6 (fun i => test101 9 (180 + i)) = true := by
  decide +kernel
theorem upto101_9_186 : allLt 186 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_180 test101_9_180
theorem test101_9_186 : allLt 6 (fun i => test101 9 (186 + i)) = true := by
  decide +kernel
theorem upto101_9_192 : allLt 192 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_186 test101_9_186
theorem test101_9_192 : allLt 6 (fun i => test101 9 (192 + i)) = true := by
  decide +kernel
theorem upto101_9_198 : allLt 198 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_192 test101_9_192
theorem test101_9_198 : allLt 6 (fun i => test101 9 (198 + i)) = true := by
  decide +kernel
theorem upto101_9_204 : allLt 204 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_198 test101_9_198
theorem test101_9_204 : allLt 6 (fun i => test101 9 (204 + i)) = true := by
  decide +kernel
theorem upto101_9_210 : allLt 210 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_204 test101_9_204
theorem test101_9_210 : allLt 6 (fun i => test101 9 (210 + i)) = true := by
  decide +kernel
theorem upto101_9_216 : allLt 216 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_210 test101_9_210
theorem test101_9_216 : allLt 6 (fun i => test101 9 (216 + i)) = true := by
  decide +kernel
theorem upto101_9_222 : allLt 222 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_216 test101_9_216
theorem test101_9_222 : allLt 6 (fun i => test101 9 (222 + i)) = true := by
  decide +kernel
theorem upto101_9_228 : allLt 228 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_222 test101_9_222
theorem test101_9_228 : allLt 6 (fun i => test101 9 (228 + i)) = true := by
  decide +kernel
theorem upto101_9_234 : allLt 234 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_228 test101_9_228
theorem test101_9_234 : allLt 6 (fun i => test101 9 (234 + i)) = true := by
  decide +kernel
theorem upto101_9_240 : allLt 240 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_234 test101_9_234
theorem test101_9_240 : allLt 8 (fun i => test101 9 (240 + i)) = true := by
  decide +kernel
theorem upto101_9_248 : allLt 248 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_240 test101_9_240
theorem test101_9_248 : allLt 11 (fun i => test101 9 (248 + i)) = true := by
  decide +kernel
theorem upto101_9_259 : allLt 259 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_248 test101_9_248
theorem test101_9_259 : allLt 13 (fun i => test101 9 (259 + i)) = true := by
  decide +kernel
theorem upto101_9_272 : allLt 272 (test101 9) = true :=
  allLt_glue _ rfl upto101_9_259 test101_9_259

theorem test101_9 : allLt (271 + 1) (test101 9) = true := upto101_9_272

theorem not_homomesic101_len_9 {m : ℕ} (pat : Equiv.Perm (Fin 9)) (adj : Fin (9 - 1) → Bool)
    (hb : ∀ i : Fin (9 - 1), i.1 + 3 < 9 → adj i = true)
    (hx : adj ⟨9 - 3, by omega⟩ = false) (hy : adj ⟨9 - 2, by omega⟩ = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin (9 + m)) => (occGen pat adj σ : ℤ)) :=
  not_homomesic_of_tests101 (K := 7) (by omega) (by decide) cap101_9 (by decide +kernel)
    (fun h => allLt_apply test101_9 m (Nat.lt_succ_of_le h)) pat adj hb hx hy

end LehmerHomomesy
