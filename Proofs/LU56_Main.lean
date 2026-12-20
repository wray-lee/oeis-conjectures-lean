import Mathlib.Data.Real.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Proofs.LU2109_Defs
import Proofs.LU55_Signs
import Proofs.LU55_Blocks
import Proofs.LU56_Bounds

/-!
Conjecture 5.6 lower bounds from the block interval machinery.
Ratios of consecutive absolute values are rewritten through zQ, so the
tail estimates become absolute value bounds on zQ and on t + 1 / zQ over
the block intervals supplied by the certificates in LU56_Bounds.
-/

namespace LU2109

/-- Listed constants for k = 1, 2, 3, 4, 5, 6, 7 at i = 0. -/
def Ck (k : Nat) : Rat :=
  if k = 1 then 2 / 7
  else if k = 2 ∨ k = 3 then 2 / 3
  else if k = 4 ∨ k = 5 then 64 / 83
  else if k = 6 ∨ k = 7 then 52071130 / 67519091
  else 0

/-- Strict tail bounds B_k > C_k. -/
def Bk (k : Nat) : Rat :=
  if k = 1 then 153016959022339 / 515781077221579
  else if k = 2 ∨ k = 3 then 153016959022339 / 209747159176901
  else if k = 4 ∨ k = 5 then 5209275830521 / 6755089780305
  else if k = 6 ∨ k = 7 then 4238173174299714643 / 5495513545208280483
  else 0

/-- Tail thresholds N_k. -/
def Nk (k : Nat) : Nat :=
  if k = 1 then 32
  else if k = 2 then 16
  else if k = 3 then 8
  else if k = 4 then 4
  else if k = 5 then 2
  else if k = 6 then 3
  else if k = 7 then 2
  else 0

/-- Extract one entry of the main certificate as a Boolean conjunction. -/
lemma cert56_entry (cb sb : Bool) (s : Nat) (hs : s < 32) :
    let iv := mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2
    let tm : Int := (if cb then 1 else -1) * t s
    ((s = 0 || geAbs (153016959022339, 515781077221579) iv.1) &&
      (s = 0 || geAbs (153016959022339, 515781077221579) iv.2) &&
      geAbs (153016959022339, 209747159176901) (uOf tm iv.1) &&
      geAbs (153016959022339, 209747159176901) (uOf tm iv.2)) = true := by
  have h := cert56Z_ok
  rw [cert56Z] at h
  have h1 := (List.all_eq_true.mp h) cb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  have hrange := h2.1.1.1.1.1.1.1.1.1.1.1
  have h3 := (List.all_eq_true.mp hrange) s (List.mem_range.mpr hs)
  exact h3

/-- Extract the residue entries of the main certificate. -/
lemma cert56_entry171 (cb sb : Bool) :
    geAbs (5209275830521, 6755089780305) (mobIccZ (partProd cb 1) (JendsZ sb).1 (JendsZ sb).2).1 = true ∧
    geAbs (5209275830521, 6755089780305) (mobIccZ (partProd cb 1) (JendsZ sb).1 (JendsZ sb).2).2 = true ∧
    geAbs (5209275830521, 6755089780305) (mobIccZ (partProd cb 17) (JendsZ sb).1 (JendsZ sb).2).1 = true ∧
    geAbs (5209275830521, 6755089780305) (mobIccZ (partProd cb 17) (JendsZ sb).1 (JendsZ sb).2).2 = true ∧
    geAbs (5209275830521, 6755089780305) (mobIccZ (partProd cb 9) (JendsZ sb).1 (JendsZ sb).2).1 = true ∧
    geAbs (5209275830521, 6755089780305) (mobIccZ (partProd cb 9) (JendsZ sb).1 (JendsZ sb).2).2 = true ∧
    geAbs (5209275830521, 6755089780305) (mobIccZ (partProd cb 25) (JendsZ sb).1 (JendsZ sb).2).1 = true ∧
    geAbs (5209275830521, 6755089780305) (mobIccZ (partProd cb 25) (JendsZ sb).1 (JendsZ sb).2).2 = true := by
  have h := cert56Z_ok
  rw [cert56Z] at h
  have h1 := (List.all_eq_true.mp h) cb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  exact ⟨h2.1.1.1.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.2, h2.1.1.1.1.1.2, h2.1.1.1.1.2, h2.1.1.1.2⟩

/-- Extract the tight block image entries of the main certificate. -/
lemma cert56_entryF6 (cb sb : Bool) :
    geAbs (153016959022339, 515781077221579) (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).1 = true ∧
    geAbs (153016959022339, 515781077221579) (mobIccZ (F6 cb) (JendsZ sb).1 (JendsZ sb).2).2 = true := by
  have h := cert56Z_ok
  rw [cert56Z] at h
  have h1 := (List.all_eq_true.mp h) cb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  exact ⟨h2.1.2, h2.2⟩

/-- Extract the odd-residue entries of the main certificate. -/
lemma cert56_entryOdd (cb sb : Bool) (i : Nat) (hi : i < 16) :
    geAbs (153016959022339, 209747159176901) (mobIccZ (partProd cb (2 * i + 1)) (JendsZ sb).1 (JendsZ sb).2).1 = true ∧
    geAbs (153016959022339, 209747159176901) (mobIccZ (partProd cb (2 * i + 1)) (JendsZ sb).1 (JendsZ sb).2).2 = true := by
  have h := cert56Z_ok
  rw [cert56Z] at h
  have h1 := (List.all_eq_true.mp h) cb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  have hodd := h2.1.1.2
  have h3 := (List.all_eq_true.mp hodd) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at h3
  exact ⟨h3.1, h3.2⟩

/-- Extract the two-step composite entries. -/
lemma cert56Two_entry (tb sb : Bool) :
    geAbs (4238173174299714643, 5495513545208280483)
      (mobIccZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb))))
        (JendsZ sb).1 (JendsZ sb).2).1 = true ∧
    geAbs (4238173174299714643, 5495513545208280483)
      (mobIccZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb))))
        (JendsZ sb).1 (JendsZ sb).2).2 = true := by
  have h := cert56TwoZ_ok
  rw [cert56TwoZ] at h
  have h1 := (List.all_eq_true.mp h) tb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  exact ⟨h2.1, h2.2⟩

/-- Extract denominator sign constancy for a partial product. -/
lemma cert56Den_entry (cb sb : Bool) (s : Nat) (hs : s <= 32) :
    denomZ (partProd cb s) (JendsZ sb).1 ≠ 0 ∧
    denomZ (partProd cb s) (JendsZ sb).2 ≠ 0 ∧
    (0 < denomZ (partProd cb s) (JendsZ sb).1) =
      (0 < denomZ (partProd cb s) (JendsZ sb).2) := by
  have h := cert56DenZ_ok
  rw [cert56DenZ] at h
  have h1 := (List.all_eq_true.mp h) cb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  have hrange := h2.1.1
  have h3 := (List.all_eq_true.mp hrange) s (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  obtain ⟨hd1, hsame⟩ := h3
  have hd1' : denomZ (partProd cb s) (JendsZ sb).1 ≠ 0 := by
    intro h0; rw [h0] at hd1; simp at hd1
  have hd2' : denomZ (partProd cb s) (JendsZ sb).2 ≠ 0 := by
    interval_cases s <;> cases cb <;> cases sb <;> decide
  have hsame' : (0 < denomZ (partProd cb s) (JendsZ sb).1) =
      (0 < denomZ (partProd cb s) (JendsZ sb).2) := by
    have h5 := hsame
    have hh : (decide (0 < denomZ (partProd cb s) (JendsZ sb).1) =
        decide (0 < denomZ (partProd cb s) (JendsZ sb).2)) ↔
        ((0 < denomZ (partProd cb s) (JendsZ sb).1) ↔
          (0 < denomZ (partProd cb s) (JendsZ sb).2)) := by simp
    exact propext (hh.mp h5)
  exact ⟨hd1', hd2', hsame'⟩

/-- Extract denominator sign constancy for the two-step composite. -/
lemma cert56DenTwo_entry (tb sb : Bool) :
    denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).1 ≠ 0 ∧
    denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).2 ≠ 0 ∧
    (0 < denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).1) =
      (0 < denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).2) := by
  have h := cert56DenZ_ok
  rw [cert56DenZ] at h
  have h1 := (List.all_eq_true.mp h) tb (by simp)
  have h2 := (List.all_eq_true.mp h1) sb (by simp)
  simp only [Bool.and_eq_true] at h2
  have h3 := (List.all_eq_true.mp h2.2) tb (by simp)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  obtain ⟨hd1, hsame⟩ := h3
  have hd1' : denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).1 ≠ 0 := by
    intro h0; rw [h0] at hd1; simp at hd1
  have hd2' : denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).2 ≠ 0 := by
    cases tb <;> cases sb <;> decide
  have hsame' : (0 < denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).1) =
      (0 < denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).2) := by
    have h5 := hsame
    have hh : (decide (0 < denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).1) =
        decide (0 < denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).2)) ↔
        ((0 < denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).1) ↔
          (0 < denomZ (matMul (Rmat2 (if tb then 1 else -1)) (matMul (F6 tb) (F6 (!tb)))) (JendsZ sb).2)) := by simp
    exact propext (hh.mp h5)
  exact ⟨hd1', hd2', hsame'⟩

/-- Convert a geAbs certificate entry to a rational absolute value bound. -/
lemma geAbs_toRat {B : Int × Int} {x : FracZ}
    (hB2 : 0 < B.2) (hx2 : 0 < x.2) (h : geAbs B x = true) :
    (B.1.natAbs : Rat) / (B.2.natAbs : Rat) <= |toRat x| := by
  have hle : B.1.natAbs * x.2.natAbs <= x.1.natAbs * B.2.natAbs := by
    have hh := h
    simp only [geAbs, decide_eq_true_eq] at hh
    exact hh
  have hd1 : (0 : Rat) < (B.2.natAbs : Rat) := by
    have : B.2.natAbs ≠ 0 := by
      intro h0
      have h2 : B.2 = 0 := by
        have h3 := Int.natAbs_eq_zero.mp h0
        exact h3
      omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have hd2 : (0 : Rat) < (x.2.natAbs : Rat) := by
    have hne : x.2.natAbs ≠ 0 := by
      intro h0
      have h2 : x.2 = 0 := Int.natAbs_eq_zero.mp h0
      omega
    exact_mod_cast Nat.pos_of_ne_zero hne
  have heqB : ((B.2.natAbs : Int) : Rat) = (B.2 : Rat) := by
    rw [Int.natAbs_of_nonneg hB2.le]
  have heqx : ((x.2.natAbs : Int) : Rat) = (x.2 : Rat) := by
    rw [Int.natAbs_of_nonneg hx2.le]
  have hcast : ((B.1.natAbs * x.2.natAbs : Nat) : Rat) <=
      ((x.1.natAbs * B.2.natAbs : Nat) : Rat) := by exact_mod_cast hle
  simp only [Nat.cast_mul] at hcast
  rw [toRat, abs_div]
  have habsx : |(x.1 : Rat)| = (x.1.natAbs : Rat) := by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have habsB2 : |(x.2 : Rat)| = (x.2.natAbs : Rat) := by
    rw [abs_of_pos (by exact_mod_cast hx2 : (0 : Rat) < (x.2 : Rat))]
    exact (heqx).symm
  rw [habsx, habsB2]
  rw [div_le_div_iff₀ hd1 hd2]
  exact hcast

/-- Block membership in the loose image interval. -/
lemma zQ_mem_loose (k s : Nat) (hk : 1 <= k) (hs : s < 32) :
    zQ (32 * k + s) ∈ Set.Icc
      (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
      (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) := by
  have hmem := zQ_block_mem k hk
  have hblk : zQ (32 * k + s) = mob (partProd (t k = 1) s) (zQ (32 * k)) :=
    zQ_block k s (by omega) (by omega)
  have hcert := certZ_toQ (t k = 1) (t (k - 1) = 1) s hs
  have hd := denom_pos_of_endpoints (M := partProd (t k = 1) s) (sb := (t (k - 1) = 1))
    hcert.dd1_ne hcert.dd2_ne hcert.dd_same
  have hJ := Jends_eq (t (k - 1) = 1)
  have hx1 : toRat (JendsZ (t (k - 1) = 1)).1 <= zQ (32 * k) := by
    have h1 : (Jends (t (k - 1) = 1)).1 = toRat (JendsZ (t (k - 1) = 1)).1 := by
      have := congrArg Prod.fst hJ; simpa using this
    rw [← h1]; exact hmem.1
  have hx2 : zQ (32 * k) <= toRat (JendsZ (t (k - 1) = 1)).2 := by
    have h1 : (Jends (t (k - 1) = 1)).2 = toRat (JendsZ (t (k - 1) = 1)).2 := by
      have := congrArg Prod.snd hJ; simpa using this
    rw [← h1]; exact hmem.2
  rw [hblk]
  have h1 := mob_mem_Icc hx1 hx2 hd
  have h2 : mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
      (toRat (JendsZ (t (k - 1) = 1)).2) =
      (toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1,
       toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) :=
    mobIcc_eq (partProd (t k = 1) s) _ _ (JendsZ_den_pos _).1 (JendsZ_den_pos _).2
      hcert.dd1_ne hcert.dd2_ne
  have e1 : (mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
      (toRat (JendsZ (t (k - 1) = 1)).2)).1 =
      toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 :=
    congrArg Prod.fst h2
  have e2 : (mobIcc (partProd (t k = 1) s) (toRat (JendsZ (t (k - 1) = 1)).1)
      (toRat (JendsZ (t (k - 1) = 1)).2)).2 =
      toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 :=
    congrArg Prod.snd h2
  simp only [mobIcc] at e1 e2
  exact ⟨e1 ▸ h1.1, e2 ▸ h1.2⟩

/-- Tight block membership at residue zero. -/
lemma zQ_mem_tight (k : Nat) (hk : 2 <= k) :
    zQ (32 * k) ∈ Set.Icc
      (toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).1)
      (toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).2) := by
  have hprev := zQ_block_mem (k - 1) (by omega)
  have hblk : zQ (32 * (k - 1) + 32) = mob (F6 (t (k - 1) = 1)) (zQ (32 * (k - 1))) := by
    have h1 := zQ_block (k - 1) 32 (by omega) (by omega)
    have h2 : partProd (t (k - 1) = 1) 32 = F6 (t (k - 1) = 1) := rfl
    rw [h2] at h1
    exact h1
  have htarget : 32 * k = 32 * (k - 1) + 32 := by omega
  have hcert0 := certZ_invQ (t (k - 1) = 1) (t (k - 2) = 1)
  have hdF6 := denom_pos_of_endpoints (M := F6 (t (k - 1) = 1)) (sb := (t (k - 2) = 1))
    hcert0.2.2.1 hcert0.2.2.2.1 hcert0.2.2.2.2
  have hJ := Jends_eq (t (k - 2) = 1)
  have hx1 : toRat (JendsZ (t (k - 2) = 1)).1 <= zQ (32 * (k - 1)) := by
    have h1 : (Jends (t (k - 2) = 1)).1 = toRat (JendsZ (t (k - 2) = 1)).1 := by
      have := congrArg Prod.fst hJ; simpa using this
    rw [← h1]
    have h2 : (k - 1) - 1 = k - 2 := by omega
    rw [h2] at hprev
    exact hprev.1
  have hx2 : zQ (32 * (k - 1)) <= toRat (JendsZ (t (k - 2) = 1)).2 := by
    have h1 : (Jends (t (k - 2) = 1)).2 = toRat (JendsZ (t (k - 2) = 1)).2 := by
      have := congrArg Prod.snd hJ; simpa using this
    rw [← h1]
    have h2 : (k - 1) - 1 = k - 2 := by omega
    rw [h2] at hprev
    exact hprev.2
  rw [htarget, hblk]
  have h1 := mob_mem_Icc hx1 hx2 hdF6
  have h2 : mobIcc (F6 (t (k - 1) = 1)) (toRat (JendsZ (t (k - 2) = 1)).1)
      (toRat (JendsZ (t (k - 2) = 1)).2) =
      (toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).1,
       toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).2) :=
    mobIcc_eq (F6 (t (k - 1) = 1)) _ _ (JendsZ_den_pos _).1 (JendsZ_den_pos _).2
      hcert0.2.2.1 hcert0.2.2.2.1
  have e1 : (mobIcc (F6 (t (k - 1) = 1)) (toRat (JendsZ (t (k - 2) = 1)).1)
      (toRat (JendsZ (t (k - 2) = 1)).2)).1 =
      toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).1 :=
    congrArg Prod.fst h2
  have e2 : (mobIcc (F6 (t (k - 1) = 1)) (toRat (JendsZ (t (k - 2) = 1)).1)
      (toRat (JendsZ (t (k - 2) = 1)).2)).2 =
      toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).2 :=
    congrArg Prod.snd h2
  simp only [mobIcc] at e1 e2
  exact ⟨e1 ▸ h1.1, e2 ▸ h1.2⟩

/-- Absolute value order on an interval with constant sign. -/
lemma abs_le_of_mem {lo hi x : Rat} {B : Rat}
    (hx : x ∈ Set.Icc lo hi) (hB : 0 <= B)
    (hlo : B <= |lo|) (hhi : B <= |hi|)
    (hsign : (0 : Rat) < lo ∨ hi < 0) : B <= |x| := by
  rcases hsign with hpos | hneg
  · have hx0 : (0 : Rat) < x := lt_of_lt_of_le hpos hx.1
    have hhi0 : (0 : Rat) < hi := lt_of_lt_of_le hx0 hx.2
    rw [abs_of_pos hx0]
    rw [abs_of_pos hpos] at hlo
    exact le_trans hlo hx.1
  · have hxlt : x < 0 := lt_of_le_of_lt hx.2 hneg
    have hloneg : lo < 0 := lt_of_le_of_lt hx.1 hxlt
    rw [abs_of_neg hxlt]
    rw [abs_of_neg hneg] at hhi
    rw [abs_of_neg hloneg] at hlo
    linarith [hx.2, hhi, hlo]

/-- Sign of the loose interval, from the certificate entry. -/
lemma loose_sign (cb sb : Bool) (s : Nat) (hs : s < 32) :
    (0 : Rat) < toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).1 ∨
    toRat (mobIccZ (partProd cb s) (JendsZ sb).1 (JendsZ sb).2).2 < 0 :=
  (certZ_toQ cb sb s hs).Isign

/-- The t value inside a block in block coordinates. -/
lemma t_blockQ (k s : Nat) (hs : s < 32) :
    (t (32 * k + s) : Rat) = (((if decide (t k = 1) then (1 : Int) else -1) * t s : Int) : Rat) := by
  have h2 : t (32 * k + s) = t k * t s := t_block k s hs
  rw [h2]
  by_cases hk1 : t k = 1
  · simp [hk1]
  · have hk2 : t k = -1 := by
      rcases t_pm_one k with hh | hh
      · exact absurd hh hk1
      · exact hh
    simp [hk1, hk2]

/-- Odd-step lower bound away from residue zero, in loose form. -/
lemma zAbs_ge_B1_loose (k s : Nat) (hk : 1 <= k) (hs : s < 32) (hs0 : s ≠ 0) :
    (153016959022339 : Rat) / 515781077221579 <= |zQ (32 * k + s)| := by
  have hmem := zQ_mem_loose k s hk hs
  have hcert := cert56_entry (t k = 1) (t (k - 1) = 1) s hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hcert
  have h1 : geAbs (153016959022339, 515781077221579)
      (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 = true := by
    rcases hcert.1.1.1 with h0 | hg
    · exfalso; apply hs0; simpa using h0
    · exact hg
  have h2 : geAbs (153016959022339, 515781077221579)
      (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 = true := by
    rcases hcert.1.1.2 with h0 | hg
    · exfalso; apply hs0; simpa using h0
    · exact hg
  have hden := mobIccZ_den_pos (M := partProd (t k = 1) s)
    (a := (JendsZ (t (k - 1) = 1)).1) (b := (JendsZ (t (k - 1) = 1)).2)
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).dd1_ne
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).dd2_ne
  have hb1 := geAbs_toRat (B := (153016959022339, 515781077221579)) (by norm_num) hden.1 h1
  have hb2 := geAbs_toRat (B := (153016959022339, 515781077221579)) (by norm_num) hden.2 h2
  have hB1eq : ((153016959022339 : Int).natAbs : Rat) / ((515781077221579 : Int).natAbs : Rat)
      = (153016959022339 : Rat) / 515781077221579 := by norm_num
  rw [hB1eq] at hb1 hb2
  exact abs_le_of_mem hmem (by norm_num) hb1 hb2 (loose_sign (t k = 1) (t (k - 1) = 1) s hs)

/-- Odd-step lower bound at residue zero, in tight form. -/
lemma zAbs_ge_B1_tight (k : Nat) (hk : 2 <= k) :
    (153016959022339 : Rat) / 515781077221579 <= |zQ (32 * k)| := by
  have hmem := zQ_mem_tight k hk
  have hcert := cert56_entryF6 (t (k - 1) = 1) (t (k - 2) = 1)
  have hden := mobIccZ_den_pos (M := F6 (t (k - 1) = 1))
    (a := (JendsZ (t (k - 2) = 1)).1) (b := (JendsZ (t (k - 2) = 1)).2)
    (certZ_invQ (t (k - 1) = 1) (t (k - 2) = 1)).2.2.1
    (certZ_invQ (t (k - 1) = 1) (t (k - 2) = 1)).2.2.2.1
  have hb1 := geAbs_toRat (B := (153016959022339, 515781077221579)) (by norm_num) hden.1 hcert.1
  have hb2 := geAbs_toRat (B := (153016959022339, 515781077221579)) (by norm_num) hden.2 hcert.2
  have hB1eq : ((153016959022339 : Int).natAbs : Rat) / ((515781077221579 : Int).natAbs : Rat)
      = (153016959022339 : Rat) / 515781077221579 := by norm_num
  rw [hB1eq] at hb1 hb2
  have hsign : (0 : Rat) < toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).1 ∨
      toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).2 < 0 := by
    have hmemJ : zQ (32 * k) ∈ Set.Icc (Jends (t (k - 1) = 1)).1 (Jends (t (k - 1) = 1)).2 :=
      zQ_block_mem k (by omega)
    have hJ := Jends_eq (t (k - 1) = 1)
    have hlo : (Jends (t (k - 1) = 1)).1 = toRat (JendsZ (t (k - 1) = 1)).1 := by
      have := congrArg Prod.fst hJ; simpa using this
    have hhi : (Jends (t (k - 1) = 1)).2 = toRat (JendsZ (t (k - 1) = 1)).2 := by
      have := congrArg Prod.snd hJ; simpa using this
    rw [hlo, hhi] at hmemJ
    have hcb : (t (k - 1) = 1) = true ∨ (t (k - 1) = 1) = false := by
      by_cases hh : t (k - 1) = 1
      · left; simp [hh]
      · right; simp [hh]
    have hzmem : zQ (32 * (k - 1)) ∈ Set.Icc (toRat (JendsZ (t (k - 2) = 1)).1)
        (toRat (JendsZ (t (k - 2) = 1)).2) := by
      have hp := zQ_block_mem (k - 1) (by omega)
      have hJ2 := Jends_eq (t (k - 2) = 1)
      have e1 : (Jends (t (k - 2) = 1)).1 = toRat (JendsZ (t (k - 2) = 1)).1 := by
        have := congrArg Prod.fst hJ2; simpa using this
      have e2 : (Jends (t (k - 2) = 1)).2 = toRat (JendsZ (t (k - 2) = 1)).2 := by
        have := congrArg Prod.snd hJ2; simpa using this
      have h2 : (k - 1) - 1 = k - 2 := by omega
      rw [h2] at hp
      rw [e1, e2] at hp
      exact hp
    have hF6 := F6_mem (t (k - 1) = 1) (t (k - 2) = 1)
      (x := zQ (32 * (k - 1))) (by
        have hJ2 := Jends_eq (t (k - 2) = 1)
        have e1 : (Jends (t (k - 2) = 1)).1 = toRat (JendsZ (t (k - 2) = 1)).1 := by
          have := congrArg Prod.fst hJ2; simpa using this
        have e2 : (Jends (t (k - 2) = 1)).2 = toRat (JendsZ (t (k - 2) = 1)).2 := by
          have := congrArg Prod.snd hJ2; simpa using this
        rw [e1, e2]; exact hzmem)
    have hzQ : zQ (32 * k) = mob (F6 (t (k - 1) = 1)) (zQ (32 * (k - 1))) := by
      have h1 := zQ_block (k - 1) 32 (by omega) (by omega)
      have h2 : partProd (t (k - 1) = 1) 32 = F6 (t (k - 1) = 1) := rfl
      rw [h2] at h1
      have ht : 32 * k = 32 * (k - 1) + 32 := by omega
      rw [ht]; exact h1
    rw [hzQ] at hmemJ
    have hJc := Jends_eq (t (k - 1) = 1)
    have f1 : (Jends (t (k - 1) = 1)).1 = toRat (JendsZ (t (k - 1) = 1)).1 := by
      have := congrArg Prod.fst hJc; simpa using this
    have f2 : (Jends (t (k - 1) = 1)).2 = toRat (JendsZ (t (k - 1) = 1)).2 := by
      have := congrArg Prod.snd hJc; simpa using this
    have hb : (t (k - 1) = 1) = true ∨ (t (k - 1) = 1) = false := by
      by_cases hh : t (k - 1) = 1
      · left; simp [hh]
      · right; simp [hh]
    rcases hb with hb1 | hb2
    · left
      have e1 : toRat (JendsZ (t (k - 1) = 1)).1 = JL := by norm_num [JendsZ, JpZ, hb1, toRat, JL]
      have hpos : (0 : Rat) < JL := by norm_num [JL]
      rw [e1] at hmemJ
      have hcertF := certZ_invQ (t (k - 1) = 1) (t (k - 2) = 1)
      have hle1 := hcertF.1
      have hle2 := hcertF.2.1
      have e2 : toRat (JendsZ (t (k - 1) = 1)).1 = JL := by simp [JendsZ, JpZ, hb1, toRat, JL]
      rw [e2] at hle1
      have hz2 : zQ (32 * k) = mob (F6 (t (k - 1) = 1)) (zQ (32 * (k - 1))) := hzQ
      have hmemtight : mob (F6 (t (k - 1) = 1)) (zQ (32 * (k - 1))) ∈ Set.Icc
          (toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).1)
          (toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).2) := by
        rw [hzQ] at hmem
        exact hmem
      have hge : JL <= toRat (mobIccZ (F6 (t (k - 1) = 1)) (JendsZ (t (k - 2) = 1)).1 (JendsZ (t (k - 2) = 1)).2).1 := hle1
      linarith [hge, hpos]
    · right
      have e2 : toRat (JendsZ (t (k - 1) = 1)).2 = -JL := by norm_num [JendsZ, JmZ, hb2, toRat, JL]
      have hneg : (-JL : Rat) < 0 := by norm_num [JL]
      have hcertF := certZ_invQ (t (k - 1) = 1) (t (k - 2) = 1)
      have hle2 := hcertF.2.1
      rw [e2] at hle2
      linarith [hle2, hneg]
  exact abs_le_of_mem hmem (by norm_num) hb1 hb2 hsign

/-- Odd-step bound at residues 1 and 17. -/
lemma zAbs_ge_B4 (k s : Nat) (hk : 1 <= k) (hs : s = 1 ∨ s = 17 ∨ s = 9 ∨ s = 25) :
    (5209275830521 : Rat) / 6755089780305 <= |zQ (32 * k + s)| := by
  have hslt : s < 32 := by omega
  have hmem := zQ_mem_loose k s hk hslt
  have hcert := cert56_entry171 (t k = 1) (t (k - 1) = 1)
  have hden := mobIccZ_den_pos (M := partProd (t k = 1) s)
    (a := (JendsZ (t (k - 1) = 1)).1) (b := (JendsZ (t (k - 1) = 1)).2)
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hslt).dd1_ne
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hslt).dd2_ne
  have hb1 : (5209275830521 : Rat) / 6755089780305 <=
      |toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1| := by
    have hg := geAbs_toRat (B := (5209275830521, 6755089780305)) (by norm_num) hden.1
      (by rcases hs with rfl | rfl | rfl | rfl; exact hcert.1; exact hcert.2.2.1; exact hcert.2.2.2.2.1; exact hcert.2.2.2.2.2.2.1)
    have hBeq : ((5209275830521 : Int).natAbs : Rat) / ((6755089780305 : Int).natAbs : Rat)
        = (5209275830521 : Rat) / 6755089780305 := by norm_num
    rwa [hBeq] at hg
  have hb2 : (5209275830521 : Rat) / 6755089780305 <=
      |toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2| := by
    have hg := geAbs_toRat (B := (5209275830521, 6755089780305)) (by norm_num) hden.2
      (by rcases hs with rfl | rfl | rfl | rfl; exact hcert.2.1; exact hcert.2.2.2.1; exact hcert.2.2.2.2.2.1; exact hcert.2.2.2.2.2.2.2)
    have hBeq : ((5209275830521 : Int).natAbs : Rat) / ((6755089780305 : Int).natAbs : Rat)
        = (5209275830521 : Rat) / 6755089780305 := by norm_num
    rwa [hBeq] at hg
  exact abs_le_of_mem hmem (by norm_num) hb1 hb2 (loose_sign (t k = 1) (t (k - 1) = 1) s hslt)

/-- Even-step lower bound for |t_m + 1 / z_m|. -/
lemma uAbs_ge_Bev (m : Nat) (hm : 32 <= m) :
    (153016959022339 : Rat) / 209747159176901 <= |(t m : Rat) + 1 / zQ m| := by
  obtain ⟨k, s, hk, hs, rfl⟩ : ∃ k s : Nat, 1 <= k ∧ s < 32 ∧ m = 32 * k + s := by
    refine ⟨m / 32, m % 32, by omega, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hmem := zQ_mem_loose k s hk hs
  have hcert := cert56_entry (t k = 1) (t (k - 1) = 1) s hs
  simp only [Bool.and_eq_true] at hcert
  have hcert' := hcert
  have hden := mobIccZ_den_pos (M := partProd (t k = 1) s)
    (a := (JendsZ (t (k - 1) = 1)).1) (b := (JendsZ (t (k - 1) = 1)).2)
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).dd1_ne
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).dd2_ne
  set lo := toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 with hlo
  set hi := toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 with hhi
  set tm : Int := (if decide (t k = 1) then 1 else -1) * t s with htmdef
  have htq : (t (32 * k + s) : Rat) = (tm : Rat) := t_blockQ k s hs
  have hsign := (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).Isign
  have h1ne : (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1 ≠ 0 := by
    intro h0
    rcases hsign with h1 | h1
    · have : toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 = 0 := by
        simp [toRat, h0]
      linarith
    · have hle : lo <= hi := le_trans hmem.1 hmem.2
      have : toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 = 0 := by
        simp [toRat, h0]
      rw [← hlo] at this
      linarith
  have h2ne : (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1 ≠ 0 := by
    intro h0
    rcases hsign with h1 | h1
    · have hle : lo <= hi := le_trans hmem.1 hmem.2
      have hh : toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 = 0 := by
        simp [toRat, h0]
      rw [← hhi] at hh
      linarith
    · have : toRat (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 = 0 := by
        simp [toRat, h0]
      linarith
  have hu1 : (153016959022339 : Rat) / 209747159176901 <= |(tm : Rat) + 1 / lo| := by
    have hg := geAbs_toRat (B := (153016959022339, 209747159176901)) (by norm_num)
      (by
        have hdu := uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1
        have hpos : 0 < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).2 := by
          simp only [uOf]
          by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1
          · simp [hd]
          · simp [hd]
            have hlt : (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1 < 0 := by omega
            omega
        exact hpos) hcert.1.2
    have hBeq : ((153016959022339 : Int).natAbs : Rat) / ((209747159176901 : Int).natAbs : Rat)
        = (153016959022339 : Rat) / 209747159176901 := by norm_num
    rw [hBeq] at hg
    rw [toRat_uOf hden.1 h1ne] at hg
    exact hg
  have hu2 : (153016959022339 : Rat) / 209747159176901 <= |(tm : Rat) + 1 / hi| := by
    have hg := geAbs_toRat (B := (153016959022339, 209747159176901)) (by norm_num)
      (by
        have hpos : 0 < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).2 := by
          simp only [uOf]
          by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1
          · simp [hd]
          · simp [hd]
            have hlt : (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1 < 0 := by omega
            omega
        exact hpos) hcert.2
    have hBeq : ((153016959022339 : Int).natAbs : Rat) / ((209747159176901 : Int).natAbs : Rat)
        = (153016959022339 : Rat) / 209747159176901 := by norm_num
    rw [hBeq] at hg
    rw [toRat_uOf hden.2 h2ne] at hg
    exact hg
  have hmemu : (tm : Rat) + 1 / zQ (32 * k + s) ∈ Set.Icc (min ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi))
      (max ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi)) := by
    have hzne : zQ (32 * k + s) ≠ 0 := by
      rcases hsign with h1 | h1
      · exact ne_of_gt (lt_of_lt_of_le h1 hmem.1)
      · exact ne_of_lt (lt_of_le_of_lt hmem.2 h1)
    have hlone : lo ≠ 0 := by
      rcases hsign with h1 | h1
      · exact ne_of_gt h1
      · exact ne_of_lt (lt_of_le_of_lt (le_trans hmem.1 hmem.2) h1)
    have hhine : hi ≠ 0 := by
      rcases hsign with h1 | h1
      · exact ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le h1 hmem.1) hmem.2)
      · exact ne_of_lt h1
    rcases hsign with hpos | hneg
    · have h1 : (0 : Rat) < lo := hpos
      have h2 : (0 : Rat) < zQ (32 * k + s) := lt_of_lt_of_le h1 hmem.1
      have h3 : (0 : Rat) < hi := lt_of_lt_of_le h2 hmem.2
      have e1 : (1 : Rat) / hi <= 1 / zQ (32 * k + s) := one_div_le_one_div_of_le h2 hmem.2
      have e2 : (1 : Rat) / zQ (32 * k + s) <= 1 / lo := one_div_le_one_div_of_le h1 hmem.1
      constructor
      · have : min ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) <= (tm : Rat) + 1 / hi := min_le_right _ _
        linarith
      · have : (tm : Rat) + 1 / lo <= max ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) := le_max_left _ _
        linarith
    · have h1 : hi < 0 := hneg
      have h2 : zQ (32 * k + s) < 0 := lt_of_le_of_lt hmem.2 h1
      have h3 : lo < 0 := lt_of_le_of_lt hmem.1 h2
      have e1 : (1 : Rat) / hi <= 1 / zQ (32 * k + s) := one_div_le_one_div_of_neg_of_le h1 hmem.2
      have e2 : (1 : Rat) / zQ (32 * k + s) <= 1 / lo := one_div_le_one_div_of_neg_of_le h2 hmem.1
      constructor
      · have : min ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) <= (tm : Rat) + 1 / hi := min_le_right _ _
        linarith
      · have : (tm : Rat) + 1 / lo <= max ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) := le_max_left _ _
        linarith
  have husign : (extSign (if leZ (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
        (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2)
      then uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1
      else uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = 1) ∨
    (extSign (if leZ (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1)
        (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2)
      then uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2
      else uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) = -1) :=
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).usign
  have husignQ : (0 : Rat) < min ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) ∨
      max ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) < 0 := by
    have hdenI := mobIccZ_den_pos (M := partProd (t k = 1) s)
      (a := (JendsZ (t (k - 1) = 1)).1) (b := (JendsZ (t (k - 1) = 1)).2)
      (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).dd1_ne
      (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).dd2_ne
    have hu1sign : (0 : Rat) < toRat (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) ↔
        (extSign (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) = 1) := by
      have h1 : (0 : Rat) < toRat (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) ↔
          0 < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1 := by
        apply toRat_pos_iff
        simp only [uOf]
        by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1
        · simp [hd]
        · simp [hd]
          omega
      have h2 : (extSign (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) = 1) ↔
          0 < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1 := by
        simp only [extSign]
        by_cases hd : (0 : Int) < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1
        · simp [hd]
        · simp only [hd, if_false]
          by_cases hd2 : (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1 < 0 <;> simp [hd2]
      exact h1.trans h2.symm
    have hu2sign : (0 : Rat) < toRat (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) ↔
        (extSign (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = 1) := by
      have h1 : (0 : Rat) < toRat (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) ↔
          0 < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1 := by
        apply toRat_pos_iff
        simp only [uOf]
        by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1
        · simp [hd]
        · simp [hd]
          omega
      have h2 : (extSign (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = 1) ↔
          0 < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1 := by
        simp only [extSign]
        by_cases hd : (0 : Int) < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1
        · simp [hd]
        · simp only [hd, if_false]
          by_cases hd2 : (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1 < 0 <;> simp [hd2]
      exact h1.trans h2.symm
    have hu1signN : (toRat (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) < 0) ↔
        (extSign (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) = -1) := by
      have h1 : (toRat (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) < 0) ↔
          (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1 < 0 := by
        apply toRat_neg_iff
        simp only [uOf]
        by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1
        · simp [hd]
        · simp [hd]
          omega
      have h2 : (extSign (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) = -1) ↔
          (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1 < 0 := by
        simp only [extSign]
        by_cases hd1 : (0 : Int) < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1
        · simp [hd1]
          omega
        · by_cases hd2 : (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1).1 < 0 <;> simp [hd1, hd2]
      exact h1.trans h2.symm
    have hu2signN : (toRat (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) < 0) ↔
        (extSign (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = -1) := by
      have h1 : (toRat (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) < 0) ↔
          (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1 < 0 := by
        apply toRat_neg_iff
        simp only [uOf]
        by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1
        · simp [hd]
        · simp [hd]
          omega
      have h2 : (extSign (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) = -1) ↔
          (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1 < 0 := by
        simp only [extSign]
        by_cases hd1 : (0 : Int) < (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1
        · simp [hd1]
          omega
        · by_cases hd2 : (uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2).1 < 0 <;> simp [hd1, hd2]
      exact h1.trans h2.symm
    set u1 := uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1 with hu1def
    set u2f := uOf tm (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2 with hu2def
    have hu1v : toRat u1 = (tm : Rat) + 1 / lo := by
      rw [hu1def]
      have := toRat_uOf (tm := tm) (w := (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1) hdenI.1 h1ne
      rw [← hlo] at this
      exact this
    have hu2v : toRat u2f = (tm : Rat) + 1 / hi := by
      rw [hu2def]
      have := toRat_uOf (tm := tm) (w := (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2) hdenI.2 h2ne
      rw [← hhi] at this
      exact this
    by_cases hle : leZ u1 u2f = true
    · have hmin : min ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) = toRat u1 := by
        rw [← hu1v, ← hu2v]
        have hle' : toRat u1 <= toRat u2f := by
          have hd1 : 0 < u1.2 := by
            rw [hu1def]
            simp only [uOf]
            by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1
            · simp [hd]
            · simp [hd]; omega
          have hd2 : 0 < u2f.2 := by
            rw [hu2def]
            simp only [uOf]
            by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1
            · simp [hd]
            · simp [hd]; omega
          exact (toRat_le_iff hd1 hd2).mpr (by simpa [leZ] using hle)
        exact min_eq_left hle'
      have hmax : max ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) = toRat u2f := by
        rw [← hu1v, ← hu2v]
        have hd1 : 0 < u1.2 := by
          rw [hu1def]
          simp only [uOf]
          by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1
          · simp [hd]
          · simp [hd]; omega
        have hd2 : 0 < u2f.2 := by
          rw [hu2def]
          simp only [uOf]
          by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1
          · simp [hd]
          · simp [hd]; omega
        have hle' : toRat u1 <= toRat u2f := (toRat_le_iff hd1 hd2).mpr (by simpa [leZ] using hle)
        exact max_eq_right hle'
      rcases husign with h1 | h1
      · left
        rw [hmin]
        have heq : (if leZ u1 u2f then u1 else u2f) = u1 := by simp [hle]
        rw [heq] at h1
        exact hu1sign.mpr h1
      · right
        rw [hmax]
        have heq : (if leZ u1 u2f then u2f else u1) = u2f := by simp [hle]
        rw [heq] at h1
        exact hu2signN.mpr h1
    · have hle : leZ u1 u2f = false := by
        cases h2 : leZ u1 u2f with
        | true => exact absurd h2 (by simpa using hle)
        | false => rfl
      have hle' : toRat u2f <= toRat u1 := by
        have hd1 : 0 < u1.2 := by
          rw [hu1def]
          simp only [uOf]
          by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).1.1
          · simp [hd]
          · simp [hd]; omega
        have hd2 : 0 < u2f.2 := by
          rw [hu2def]
          simp only [uOf]
          by_cases hd : (0 : Int) < (mobIccZ (partProd (t k = 1) s) (JendsZ (t (k - 1) = 1)).1 (JendsZ (t (k - 1) = 1)).2).2.1
          · simp [hd]
          · simp [hd]; omega
        have hleZ : u2f.1 * u1.2 <= u1.1 * u2f.2 := by
          have : ¬ (u1.1 * u2f.2 <= u2f.1 * u1.2) := by
            intro hc
            have : leZ u1 u2f = true := by simp [leZ, hc]
            rw [this] at hle
            simp at hle
          omega
        exact (toRat_le_iff hd2 hd1).mpr hleZ
      have hmin : min ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) = toRat u2f := by
        rw [← hu1v, ← hu2v]; exact min_eq_right hle'
      have hmax : max ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) = toRat u1 := by
        rw [← hu1v, ← hu2v]; exact max_eq_left hle'
      rcases husign with h1 | h1
      · left
        rw [hmin]
        have heq : (if leZ u1 u2f then u1 else u2f) = u2f := by simp [hle]
        rw [heq] at h1
        exact hu2sign.mpr h1
      · right
        rw [hmax]
        have heq : (if leZ u1 u2f then u2f else u1) = u1 := by simp [hle]
        rw [heq] at h1
        exact hu1signN.mpr h1
  have hres := abs_le_of_mem hmemu (by norm_num)
    (B := (153016959022339 : Rat) / 209747159176901)
    (by
      rcases le_total ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) with hc | hc
      · rw [min_eq_left hc]; exact hu1
      · rw [min_eq_right hc]; exact hu2)
    (by
      rcases le_total ((tm : Rat) + 1 / lo) ((tm : Rat) + 1 / hi) with hc | hc
      · rw [max_eq_right hc]; exact hu2
      · rw [max_eq_left hc]; exact hu1)
    husignQ
  rw [htq]
  exact hres


/-- Nonvanishing of even-indexed terms. -/
lemma h_even_ne (m : Nat) (hm : 1 <= m) : h (2 * m) ≠ 0 :=
  ne_of_lt (h_even_neg m hm)

/-- Nonvanishing of odd-indexed terms away from index 3. -/
lemma h_ne_of_ne_zero_three (n : Nat) (hn : n ≠ 0) (hn3 : n ≠ 3) : h n ≠ 0 := by
  intro hz
  rcases (h_eq_zero_iff n).mp hz with h0 | h3
  · exact hn h0
  · exact hn3 h3

/-- Odd ratio identity: |h_{2m+1}| = |z_{m+1}| * |h_{2m}|. -/
lemma odd_ratio (m : Nat) (hm : 1 <= m) :
    |(h (2 * m + 1) : Rat)| = |zQ (m + 1)| * |(h (2 * m) : Rat)| := by
  have hne : h (2 * m) ≠ 0 := h_even_ne m hm
  have e : zQ (m + 1) = (h (2 * m + 1) : Rat) / (h (2 * m) : Rat) := by
    unfold zQ
    have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have e2 : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [e1, e2]
  rw [e, abs_div]
  have hd : |(h (2 * m) : Rat)| ≠ 0 := by
    rw [abs_ne_zero]
    exact_mod_cast hne
  field_simp

/-- Even ratio identity: |h_{2m}| = |t_m + 1/z_m| * |h_{2m-1}|. -/
lemma even_ratio (m : Nat) (hm : 3 <= m) :
    |(h (2 * m) : Rat)| = |(t m : Rat) + 1 / zQ m| * |(h (2 * m - 1) : Rat)| := by
  have hodd_ne : h (2 * m - 1) ≠ 0 := by
    have h1 : h (2 * m - 1) ≠ 0 := by
      intro hz
      have h2 : (2 * m - 1) = 0 ∨ (2 * m - 1) = 3 := (h_eq_zero_iff _).mp hz
      omega
    exact h1
  have hprev_ne : h (2 * m - 2) ≠ 0 := by
    have h1 : h (2 * (m - 1)) ≠ 0 := h_even_ne (m - 1) (by omega)
    have e : 2 * (m - 1) = 2 * m - 2 := by omega
    rwa [e] at h1
  have hz : zQ m ≠ 0 := by
    unfold zQ
    exact div_ne_zero (by exact_mod_cast hodd_ne) (by exact_mod_cast hprev_ne)
  have hr := h_even_rec m (by omega)
  have hrQ : (h (2 * m) : Rat) = (h (2 * m - 2) : Rat) + (t m : Rat) * (h (2 * m - 1) : Rat) := by
    exact_mod_cast hr
  have e : (t m : Rat) + 1 / zQ m = (h (2 * m) : Rat) / (h (2 * m - 1) : Rat) := by
    have hd1 : (h (2 * m - 1) : Rat) ≠ 0 := by exact_mod_cast hodd_ne
    have hd2 : (h (2 * m - 2) : Rat) ≠ 0 := by exact_mod_cast hprev_ne
    unfold zQ
    rw [hrQ]
    field_simp
    ring
  rw [e, abs_div]
  have hd : |(h (2 * m - 1) : Rat)| ≠ 0 := by
    rw [abs_ne_zero]
    exact_mod_cast hodd_ne
  field_simp

/-- Odd step from an even index via zQ. -/
lemma odd_mul_of_even {B : Rat} {m : Nat}
    (hm : 1 <= m) (hz : B <= |zQ (m + 1)|) :
    B * |(h (2 * m) : Rat)| <= |(h (2 * m + 1) : Rat)| := by
  rw [odd_ratio m hm]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

/-- Even step from an odd index via the u quantity. -/
lemma even_mul_of_odd {B : Rat} {m : Nat}
    (hm : 3 <= m) (hu : B <= |(t m : Rat) + 1 / zQ m|) :
    B * |(h (2 * m - 1) : Rat)| <= |(h (2 * m) : Rat)| := by
  rw [even_ratio m hm]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

/-- Convert an even-step bound into a multiplicative bound. -/
lemma mul_bound_of_even {B : Rat} {m : Nat}
    (hB : (0 : Rat) <= B) (hm : 3 <= m)
    (hu : B <= |(t m : Rat) + 1 / zQ m|) :
    B * |(h (2 * m - 1) : Rat)| <= |(h (2 * m) : Rat)| := by
  rw [even_ratio m hm]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

/-- Odd tail bound for all sufficiently large odd steps. -/
lemma odd_step_B1 (M : Nat) (hM : 64 <= M) :
    (153016959022339 : Rat) / 515781077221579 * |(h M : Rat)| <= |(h (M + 1) : Rat)| := by
  by_cases hev : Even M
  · obtain ⟨m, hm⟩ := hev
    have hm1 : 1 <= m := by omega
    have hj : 33 <= m + 1 := by omega
    have hz : (153016959022339 : Rat) / 515781077221579 <= |zQ (m + 1)| := by
      obtain ⟨k, s, hk, hs, hjeq⟩ : ∃ k s : Nat, 1 <= k ∧ s < 32 ∧ m + 1 = 32 * k + s := by
        refine ⟨(m + 1) / 32, (m + 1) % 32, by omega, Nat.mod_lt _ (by norm_num), ?_⟩
        omega
      rw [hjeq]
      by_cases hs0 : s = 0
      · subst hs0
        have hk2 : 2 <= k := by omega
        have h := zAbs_ge_B1_tight k hk2
        simpa using h
      · exact zAbs_ge_B1_loose k s hk hs hs0
    have hgoal := odd_mul_of_even hm1 hz
    have e1 : 2 * m = M := by omega
    have e2 : 2 * m + 1 = M + 1 := by omega
    rw [← e2, ← e1]
    exact hgoal
  · have hodd : Odd M := Nat.not_even_iff_odd.mp hev
    obtain ⟨m, hm⟩ := hodd
    -- M = 2m+1, ratio to M+1 = 2(m+1) is the even step at j = m+1
    have hu : (153016959022339 : Rat) / 515781077221579 <= |(t (m + 1) : Rat) + 1 / zQ (m + 1)| := by
      have hBev := uAbs_ge_Bev (m + 1) (by omega)
      have hle : (153016959022339 : Rat) / 515781077221579 <=
          (153016959022339 : Rat) / 209747159176901 := by norm_num
      exact le_trans hle hBev
    have hgoal := even_mul_of_odd (B := (153016959022339 : Rat) / 515781077221579) (m := m + 1) (by omega) hu
    have e1 : 2 * (m + 1) - 1 = M := by omega
    have e2 : 2 * (m + 1) = M + 1 := by omega
    rw [← e2, ← e1]
    exact hgoal

/-- Even tail bound. -/
lemma even_step_Bev (m : Nat) (hm : 32 <= m) :
    (153016959022339 : Rat) / 209747159176901 * |(h (2 * m - 1) : Rat)| <=
      |(h (2 * m) : Rat)| :=
  mul_bound_of_even (by norm_num) (by omega) (uAbs_ge_Bev m hm)

/-- Odd tail bound at residues 0 and 16 modulo 32 for the predecessor. -/
lemma odd_step_B4 (M : Nat) (hM : 64 <= M)
    (hres : M % 32 = 0 ∨ M % 32 = 16) :
    (5209275830521 : Rat) / 6755089780305 * |(h M : Rat)| <= |(h (M + 1) : Rat)| := by
  have hev : Even M := by
    refine ⟨M / 2, ?_⟩
    rcases hres with h0 | h16 <;> omega
  obtain ⟨m, hm⟩ := hev
  have hm1 : 1 <= m := by omega
  have hz : (5209275830521 : Rat) / 6755089780305 <= |zQ (m + 1)| := by
    obtain ⟨k, s, hk, hs, hjeq⟩ : ∃ k s : Nat, 1 <= k ∧ s < 32 ∧ m + 1 = 32 * k + s := by
      refine ⟨(m + 1) / 32, (m + 1) % 32, Nat.div_pos (by omega) (by norm_num), Nat.mod_lt _ (by norm_num), ?_⟩
      omega
    have hs' : s = 1 ∨ s = 9 ∨ s = 17 ∨ s = 25 := by
      have hmodeq : (m + 1) % 32 = s := by
        rw [hjeq, Nat.mul_comm 32 k, Nat.add_comm (k * 32) s, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hs
      have hm32 : m % 32 = 0 ∨ m % 32 = 8 ∨ m % 32 = 16 ∨ m % 32 = 24 := by
        have hM32 : M % 32 = 0 ∨ M % 32 = 16 := hres
        omega
      rcases hm32 with h0 | h16 | h24 | h24'
      · have h1 : (m + 1) % 32 = 1 := by omega
        left
        omega
      · have h9 : (m + 1) % 32 = 9 := by omega
        right; left
        omega
      · have h17 : (m + 1) % 32 = 17 := by omega
        right; right; left
        omega
      · have h25 : (m + 1) % 32 = 25 := by omega
        right; right; right
        omega
    rw [hjeq]
    exact zAbs_ge_B4 k s hk (by rcases hs' with h | h | h | h <;> simp [h])
  have hgoal := odd_mul_of_even hm1 hz
  have e1 : 2 * m = M := by omega
  have e2 : 2 * m + 1 = M + 1 := by omega
  rw [← e2, ← e1]
  exact hgoal

/-- The Rmat2 step for the two-step argument. -/
lemma mob_Rmat2 (tm : Int) (x : Rat) (hden : x + (tm : Rat) ≠ 0) :
    mob (Rmat2 tm) x = -1 / (x + (tm : Rat)) := by
  simp [mob, Rmat2, hden]

/-- Composition of Mobius actions. -/
lemma mob_comp {A B : Mat2} {x : Rat}
    (hB : ((B.2.2.1 : Rat)) * x + (B.2.2.2 : Rat) ≠ 0)
    (hAB : ((matMul A B).2.2.1 : Rat) * x + (matMul A B).2.2.2 ≠ 0) :
    mob (matMul A B) x = mob A (mob B x) :=
  mob_matMul hB hAB

/-- Denominator nonvanishing on the block interval. -/
lemma denom_ne_of_mem {M : Mat2} {sb : Bool} {x : Rat}
    (h1 : denomZ M (JendsZ sb).1 ≠ 0) (h2 : denomZ M (JendsZ sb).2 ≠ 0)
    (hsame : (0 < denomZ M (JendsZ sb).1) = (0 < denomZ M (JendsZ sb).2))
    (hx : x ∈ Set.Icc (toRat (JendsZ sb).1) (toRat (JendsZ sb).2)) :
    ((M.2.2.1 : Rat)) * x + (M.2.2.2 : Rat) ≠ 0 := by
  have hd := denom_pos_of_endpoints h1 h2 hsame x hx.1 hx.2
  rcases hd with h | h <;> linarith

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
/-- Two-step odd bound for indices 64m+1 with m >= 3 in the equal case. -/
lemma two_step_B6 (m : Nat) (hm : 3 <= m)
    (heq : t (m - 1) = t m) :
    (4238173174299714643 : Rat) / 5495513545208280483 * |(h (64 * m) : Rat)| <=
      |(h (64 * m + 1) : Rat)| := by
  set tm := t m with htmdef
  have htm : tm = 1 ∨ tm = -1 := t_pm_one m
  have hprevne : t (m - 2) = -tm := by
    by_contra hc
    have h1 : t (m - 2) = tm := by
      rcases t_pm_one (m - 2) with hh | hh <;> rcases htm with ht | ht <;>
        omega
    have hno := t_no_three_eq (m - 1) (by omega)
    have e2 : m - 1 - 1 = m - 2 := by omega
    have e3 : m - 1 + 1 = m := by omega
    rw [e2, e3] at hno
    exact hno ⟨h1.trans heq.symm, heq⟩
  have hbase := zQ_block_mem (m - 2) (by omega)
  have hstep1 : zQ (32 * (m - 1)) =
      mob (F6 (t (m - 2) = 1)) (zQ (32 * (m - 2))) := by
    have h1 := zQ_block (m - 2) 32 (by omega) (by omega)
    have h2 : partProd (t (m - 2) = 1) 32 = F6 (t (m - 2) = 1) := rfl
    rw [h2] at h1
    have ht : 32 * (m - 1) = 32 * (m - 2) + 32 := by omega
    rw [ht]; exact h1
  have hstep2 : zQ (32 * m) = mob (F6 (t (m - 1) = 1)) (zQ (32 * (m - 1))) := by
    have h1 := zQ_block (m - 1) 32 (by omega) (by omega)
    have h2 : partProd (t (m - 1) = 1) 32 = F6 (t (m - 1) = 1) := rfl
    rw [h2] at h1
    have ht : 32 * m = 32 * (m - 1) + 32 := by omega
    rw [ht]; exact h1
  have hsucc : zQ (32 * m + 1) = -1 / (zQ (32 * m) + (t (32 * m) : Rat)) :=
    zQ_succ (32 * m) (by omega)
  have ht32 : t (32 * m) = tm := by
    have h1 : t (32 * m + 0) = t m * t 0 := t_block m 0 (by norm_num)
    simp [t_zero] at h1
    rw [h1]
  have hcomp : zQ (32 * m + 1) =
      mob (matMul (Rmat2 tm) (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))))
        (zQ (32 * (m - 2))) := by
    have hF1 := certZ_invQ (t (m - 2) = 1) (t (m - 3) = 1)
    have hF2 := certZ_invQ (t (m - 1) = 1) (t (m - 2) = 1)
    have hJb := Jends_eq (t (m - 3) = 1)
    have hx1 : toRat (JendsZ (t (m - 3) = 1)).1 <= zQ (32 * (m - 2)) := by
      have e1 : (Jends (t (m - 3) = 1)).1 = toRat (JendsZ (t (m - 3) = 1)).1 := by
        have := congrArg Prod.fst hJb; simpa using this
      rw [← e1]
      have h2 : (m - 2) - 1 = m - 3 := by omega
      rw [h2] at hbase
      exact hbase.1
    have hx2 : zQ (32 * (m - 2)) <= toRat (JendsZ (t (m - 3) = 1)).2 := by
      have e2 : (Jends (t (m - 3) = 1)).2 = toRat (JendsZ (t (m - 3) = 1)).2 := by
        have := congrArg Prod.snd hJb; simpa using this
      rw [← e2]
      have h2 : (m - 2) - 1 = m - 3 := by omega
      rw [h2] at hbase
      exact hbase.2
    have hd1 := denom_ne_of_mem (M := F6 (t (m - 2) = 1)) (sb := (t (m - 3) = 1))
      hF1.2.2.1 hF1.2.2.2.1 hF1.2.2.2.2 ⟨hx1, hx2⟩
    have hmem1 : mob (F6 (t (m - 2) = 1)) (zQ (32 * (m - 2))) ∈
        Set.Icc (Jends (t (m - 2) = 1)).1 (Jends (t (m - 2) = 1)).2 :=
      F6_mem _ _ (by
        have hJ2 := Jends_eq (t (m - 3) = 1)
        have e1 : (Jends (t (m - 3) = 1)).1 = toRat (JendsZ (t (m - 3) = 1)).1 := by
          have := congrArg Prod.fst hJ2; simpa using this
        have e2 : (Jends (t (m - 3) = 1)).2 = toRat (JendsZ (t (m - 3) = 1)).2 := by
          have := congrArg Prod.snd hJ2; simpa using this
        rw [e1, e2]; exact ⟨hx1, hx2⟩)
    have hmem1R : mob (F6 (t (m - 2) = 1)) (zQ (32 * (m - 2))) ∈
        Set.Icc (toRat (JendsZ (t (m - 2) = 1)).1) (toRat (JendsZ (t (m - 2) = 1)).2) := by
      have hJ2 := Jends_eq (t (m - 2) = 1)
      have e1 : (Jends (t (m - 2) = 1)).1 = toRat (JendsZ (t (m - 2) = 1)).1 := by
        have := congrArg Prod.fst hJ2; simpa using this
      have e2 : (Jends (t (m - 2) = 1)).2 = toRat (JendsZ (t (m - 2) = 1)).2 := by
        have := congrArg Prod.snd hJ2; simpa using this
      rw [e1, e2] at hmem1
      exact hmem1
    have hd2 := denom_ne_of_mem (M := F6 (t (m - 1) = 1)) (sb := (t (m - 2) = 1))
      hF2.2.2.1 hF2.2.2.2.1 hF2.2.2.2.2 hmem1R
    have hdF1x : ((F6 (t (m - 2) = 1)).2.2.1 : Rat) * zQ (32 * (m - 2)) +
        (F6 (t (m - 2) = 1)).2.2.2 ≠ 0 := hd1
    have hdAB1 : ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.1 : Rat) *
        zQ (32 * (m - 2)) + (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.2 ≠ 0 := by
      have hcast : ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.1 : Rat) =
          ((F6 (t (m - 1) = 1)).2.2.1 : Rat) * ((F6 (t (m - 2) = 1)).1 : Rat) +
            ((F6 (t (m - 1) = 1)).2.2.2 : Rat) * ((F6 (t (m - 2) = 1)).2.2.1 : Rat) := by
        simp [matMul]
      have hcast2 : ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.2 : Rat) =
          ((F6 (t (m - 1) = 1)).2.2.1 : Rat) * ((F6 (t (m - 2) = 1)).2.1 : Rat) +
            ((F6 (t (m - 1) = 1)).2.2.2 : Rat) * ((F6 (t (m - 2) = 1)).2.2.2 : Rat) := by
        simp [matMul]
      rw [hcast, hcast2]
      have hrewrite : (((F6 (t (m - 1) = 1)).2.2.1 : Rat) * ((F6 (t (m - 2) = 1)).1 : Rat) +
            ((F6 (t (m - 1) = 1)).2.2.2 : Rat) * ((F6 (t (m - 2) = 1)).2.2.1 : Rat)) *
          zQ (32 * (m - 2)) +
          (((F6 (t (m - 1) = 1)).2.2.1 : Rat) * ((F6 (t (m - 2) = 1)).2.1 : Rat) +
            ((F6 (t (m - 1) = 1)).2.2.2 : Rat) * ((F6 (t (m - 2) = 1)).2.2.2 : Rat)) =
          (((F6 (t (m - 1) = 1)).2.2.1 : Rat) * mob (F6 (t (m - 2) = 1)) (zQ (32 * (m - 2))) +
            ((F6 (t (m - 1) = 1)).2.2.2 : Rat)) *
            (((F6 (t (m - 2) = 1)).2.2.1 : Rat) * zQ (32 * (m - 2)) +
              ((F6 (t (m - 2) = 1)).2.2.2 : Rat)) := by
        simp [mob]
        field_simp [hdF1x]
        ring
      rw [hrewrite]
      exact mul_ne_zero hd2 hdF1x
    have hcomp1 : mob (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))) (zQ (32 * (m - 2))) =
        mob (F6 (t (m - 1) = 1)) (mob (F6 (t (m - 2) = 1)) (zQ (32 * (m - 2)))) :=
      mob_comp hdF1x hdAB1
    have hmem2 : mob (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))) (zQ (32 * (m - 2))) =
        zQ (32 * m) := by
      rw [hcomp1, ← hstep1, ← hstep2]
    have hdenR : zQ (32 * m) + (tm : Rat) ≠ 0 := by
      have h1 : zQ (32 * m) + (t (32 * m) : Rat) ≠ 0 := zQ_add_t_ne (32 * m) (by omega)
      rwa [ht32] at h1
    have hdR : ((Rmat2 tm).2.2.1 : Rat) * zQ (32 * m) + (Rmat2 tm).2.2.2 ≠ 0 := by
      simp [Rmat2]
      exact hdenR
    have hdAB2 : ((matMul (Rmat2 tm) (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1)))).2.2.1 : Rat) *
        zQ (32 * (m - 2)) +
        (matMul (Rmat2 tm) (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1)))).2.2.2 ≠ 0 := by
      intro hz
      have hcast : ((matMul (Rmat2 tm) (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1)))).2.2.1 : Rat) =
          ((Rmat2 tm).2.2.1 : Rat) * ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).1 : Rat) +
            ((Rmat2 tm).2.2.2 : Rat) * ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.1 : Rat) := by
        simp [matMul]
      have hcast2 : ((matMul (Rmat2 tm) (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1)))).2.2.2 : Rat) =
          ((Rmat2 tm).2.2.1 : Rat) * ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.1 : Rat) +
            ((Rmat2 tm).2.2.2 : Rat) * ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.2 : Rat) := by
        simp [matMul]
      rw [hcast, hcast2] at hz
      have hrewrite : (((Rmat2 tm).2.2.1 : Rat) * ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).1 : Rat) +
            ((Rmat2 tm).2.2.2 : Rat) * ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.1 : Rat)) *
          zQ (32 * (m - 2)) +
          (((Rmat2 tm).2.2.1 : Rat) * ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.1 : Rat) +
            ((Rmat2 tm).2.2.2 : Rat) * ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.2 : Rat)) =
          (((Rmat2 tm).2.2.1 : Rat) * mob (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))) (zQ (32 * (m - 2))) +
            ((Rmat2 tm).2.2.2 : Rat)) *
            (((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.1 : Rat) * zQ (32 * (m - 2)) +
              ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.2 : Rat)) := by
        simp [mob]
        field_simp [hdAB1]
        ring
      rw [hrewrite, hmem2] at hz
      have hR0 : ((Rmat2 tm).2.2.1 : Rat) * zQ (32 * m) + (Rmat2 tm).2.2.2 = 0 := by
        have hprod : (((Rmat2 tm).2.2.1 : Rat) * zQ (32 * m) +
            ((Rmat2 tm).2.2.2 : Rat)) *
            (((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.1 : Rat) * zQ (32 * (m - 2)) +
              ((matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))).2.2.2 : Rat)) = 0 := hz
        rcases mul_eq_zero.mp hprod with h1 | h2
        · exact h1
        · exact absurd h2 hdAB1
      exact hdR hR0
    have hcomp2 : mob (matMul (Rmat2 tm) (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))))
        (zQ (32 * (m - 2))) =
        mob (Rmat2 tm) (mob (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))) (zQ (32 * (m - 2)))) :=
      mob_comp hdAB1 hdAB2
    rw [hsucc, ht32, ← mob_Rmat2 tm (zQ (32 * m)) hdenR, ← hmem2, ← hcomp2]
  have htb : (t (m - 1) = 1) = (tm = 1) := by
    simp only [heq]
  have htb2 : (t (m - 2) = 1) = (!(tm = 1)) := by
    by_cases htm1 : tm = 1
    · rw [hprevne, htm1]
      simp
    · have htm1' : tm = -1 := by rcases htm with hh | hh <;> simp_all
      rw [hprevne, htm1']
      simp [htm1]
  have hmat : matMul (Rmat2 tm) (matMul (F6 (t (m - 1) = 1)) (F6 (t (m - 2) = 1))) =
      matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))) := by
    simp only [htb, htb2]
    by_cases htm1 : tm = 1
    · simp [htm1]
    · have htm' : tm = -1 := by rcases htm with hh | hh <;> simp_all
      simp [htm1, htm']
  have hmemMc : zQ (32 * m + 1) ∈ Set.Icc
      (toRat (mobIccZ (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
        (JendsZ (t (m - 3) = 1)).1 (JendsZ (t (m - 3) = 1)).2).1)
      (toRat (mobIccZ (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
        (JendsZ (t (m - 3) = 1)).1 (JendsZ (t (m - 3) = 1)).2).2) := by
    have hF1 := certZ_invQ (t (m - 2) = 1) (t (m - 3) = 1)
    have hF2 := certZ_invQ (t (m - 1) = 1) (t (m - 2) = 1)
    have hJb := Jends_eq (t (m - 3) = 1)
    have hx1 : toRat (JendsZ (t (m - 3) = 1)).1 <= zQ (32 * (m - 2)) := by
      have e1 : (Jends (t (m - 3) = 1)).1 = toRat (JendsZ (t (m - 3) = 1)).1 := by
        have := congrArg Prod.fst hJb; simpa using this
      rw [← e1]
      have h2 : (m - 2) - 1 = m - 3 := by omega
      have hb2 := zQ_block_mem (m - 2) (by omega)
      rw [h2] at hb2
      exact hb2.1
    have hx2 : zQ (32 * (m - 2)) <= toRat (JendsZ (t (m - 3) = 1)).2 := by
      have e2 : (Jends (t (m - 3) = 1)).2 = toRat (JendsZ (t (m - 3) = 1)).2 := by
        have := congrArg Prod.snd hJb; simpa using this
      rw [← e2]
      have h2 : (m - 2) - 1 = m - 3 := by omega
      have hb2 := zQ_block_mem (m - 2) (by omega)
      rw [h2] at hb2
      exact hb2.2
    rw [hcomp, hmat]
    have hdMc := denom_pos_of_endpoints (M := matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1))))) (sb := (t (m - 3) = 1))
      (cert56DenTwo_entry (tm = 1) (t (m - 3) = 1)).1
      (cert56DenTwo_entry (tm = 1) (t (m - 3) = 1)).2.1
      (cert56DenTwo_entry (tm = 1) (t (m - 3) = 1)).2.2
    have h1 := mob_mem_Icc hx1 hx2 hdMc
    have h2 : mobIcc (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
        (toRat (JendsZ (t (m - 3) = 1)).1) (toRat (JendsZ (t (m - 3) = 1)).2) =
        (toRat (mobIccZ (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
          (JendsZ (t (m - 3) = 1)).1 (JendsZ (t (m - 3) = 1)).2).1,
         toRat (mobIccZ (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
          (JendsZ (t (m - 3) = 1)).1 (JendsZ (t (m - 3) = 1)).2).2) :=
      mobIcc_eq _ _ _ (JendsZ_den_pos _).1 (JendsZ_den_pos _).2
        (cert56DenTwo_entry (tm = 1) (t (m - 3) = 1)).1
        (cert56DenTwo_entry (tm = 1) (t (m - 3) = 1)).2.1
    have e1 : (mobIcc (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
        (toRat (JendsZ (t (m - 3) = 1)).1) (toRat (JendsZ (t (m - 3) = 1)).2)).1 =
        toRat (mobIccZ (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
          (JendsZ (t (m - 3) = 1)).1 (JendsZ (t (m - 3) = 1)).2).1 :=
      congrArg Prod.fst h2
    have e2 : (mobIcc (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
        (toRat (JendsZ (t (m - 3) = 1)).1) (toRat (JendsZ (t (m - 3) = 1)).2)).2 =
        toRat (mobIccZ (matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
          (JendsZ (t (m - 3) = 1)).1 (JendsZ (t (m - 3) = 1)).2).2 :=
      congrArg Prod.snd h2
    simp only [mobIcc] at e1 e2
    exact ⟨e1 ▸ h1.1, e2 ▸ h1.2⟩
  have hden := mobIccZ_den_pos (M := matMul (Rmat2 (if decide (tm = 1) then 1 else -1)) (matMul (F6 (tm = 1)) (F6 (!(tm = 1)))))
    (a := (JendsZ (t (m - 3) = 1)).1) (b := (JendsZ (t (m - 3) = 1)).2)
    (cert56DenTwo_entry (tm = 1) (t (m - 3) = 1)).1
    (cert56DenTwo_entry (tm = 1) (t (m - 3) = 1)).2.1
  have hb1 := geAbs_toRat (B := (4238173174299714643, 5495513545208280483)) (by norm_num) hden.1
    (cert56Two_entry (tm = 1) (t (m - 3) = 1)).1
  have hb2 := geAbs_toRat (B := (4238173174299714643, 5495513545208280483)) (by norm_num) hden.2
    (cert56Two_entry (tm = 1) (t (m - 3) = 1)).2
  have hBeq : ((4238173174299714643 : Int).natAbs : Rat) / ((5495513545208280483 : Int).natAbs : Rat)
      = (4238173174299714643 : Rat) / 5495513545208280483 := by norm_num
  rw [hBeq] at hb1 hb2
  have signAux (a b : Bool) :
      let A := matMul (Rmat2 (if a then 1 else -1)) (matMul (F6 a) (F6 (!a)))
      let I := mobIccZ A (JendsZ b).1 (JendsZ b).2
      0 < I.1.1 ∨ I.2.1 < 0 := by
    cases a <;> cases b <;> decide
  have hzbound := abs_le_of_mem hmemMc (by norm_num) hb1 hb2
    ((signAux (t m = 1) (t (m - 3) = 1)).imp (toRat_pos_iff hden.1).mpr (toRat_neg_iff hden.2).mpr)
  rw [show 64 * m = 2 * (32 * m) by ring]
  exact odd_mul_of_even (by omega) hzbound

/-- Integer bound to rational bound for a product comparison. -/
lemma rat_bound_of_int {c d a b : Int}
    (hd : 0 < d) (h : c * a <= d * b) :
    (c : Rat) / d * (a : Rat) <= (b : Rat) := by
  have hdpos : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]
  have hcast : ((c * a : Int) : Rat) <= ((d * b : Int) : Rat) := by exact_mod_cast h
  push_cast at hcast ⊢
  rw [mul_comm (d : Rat)] at hcast
  exact hcast

/-- Absolute value of an integer cast to Rat, in natAbs form. -/
lemma abs_int_cast (x : Int) : |(x : Rat)| = (x.natAbs : Rat) := by
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]

/-- The global bound for indices at least 64. -/
lemma global_sq (n : Nat) (hn : 64 <= n) :
    (2 : Rat) / 7 * |(h (n - 1) : Rat)| <= |(h n : Rat)| := by
  by_cases hev : Even n
  · obtain ⟨m, hm⟩ := hev
    have hstep := even_step_Bev m (by omega)
    have e1 : 2 * m - 1 = n - 1 := by omega
    have e2 : 2 * m = n := by omega
    rw [e1, e2] at hstep
    have hle : (2 : Rat) / 7 <= (153016959022339 : Rat) / 209747159176901 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) hstep
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    obtain ⟨m, hm⟩ := hodd
    have hstep := odd_step_B1 (2 * m) (by omega)
    have e1 : 2 * m + 1 = n := by omega
    have e2 : 2 * m = n - 1 := by omega
    rw [e1, e2] at hstep
    have hle : (2 : Rat) / 7 <= (153016959022339 : Rat) / 515781077221579 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) hstep

/-- Strictness of the global bound for indices at least 64. -/
lemma global_sq_strict (n : Nat) (hn : 64 <= n) :
    (2 : Rat) / 7 * |(h (n - 1) : Rat)| < |(h n : Rat)| := by
  have hpos : (0 : Rat) < |(h (n - 1) : Rat)| := by
    rw [abs_pos]
    have hne : h (n - 1) ≠ 0 := h_ne_of_ne_zero_three (n - 1) (by omega) (by omega)
    exact_mod_cast hne
  by_cases hev : Even n
  · obtain ⟨m, hm⟩ := hev
    have hstep := even_step_Bev m (by omega)
    have e1 : 2 * m - 1 = n - 1 := by omega
    have e2 : 2 * m = n := by omega
    rw [e1, e2] at hstep
    have hlt : (2 : Rat) / 7 < (153016959022339 : Rat) / 209747159176901 := by norm_num
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hpos) hstep
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    obtain ⟨m, hm⟩ := hodd
    have hstep := odd_step_B1 (2 * m) (by omega)
    have e1 : 2 * m + 1 = n := by omega
    have e2 : 2 * m = n - 1 := by omega
    rw [e1, e2] at hstep
    have hlt : (2 : Rat) / 7 < (153016959022339 : Rat) / 515781077221579 := by norm_num
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hpos) hstep

/-- Global lower bound (Part 1). -/
theorem conjecture_5_6_global_lower :
    ∀ n : Nat, 4 <= n ->
      (2 : Rat) / 7 * |(h (n - 1) : Rat)| <= |(h n : Rat)| := by
  intro n hn
  by_cases h64 : n < 64
  · have hint := (small_global_int n hn h64).1
    have h := rat_bound_of_int (c := (2 : Int)) (d := (7 : Int))
      (a := ((h (n - 1)).natAbs : Int)) (b := ((h n).natAbs : Int))
      (by norm_num) (by exact_mod_cast hint)
    rwa [abs_int_cast, abs_int_cast]
  · push Not at h64
    exact global_sq n h64

/-- Equality case of the global lower bound (Part 1). -/
theorem conjecture_5_6_global_lower_eq_iff :
    ∀ n : Nat, 4 <= n ->
      ((2 : Rat) / 7 * |(h (n - 1) : Rat)| = |(h n : Rat)| ↔ n = 15) := by
  intro n hn
  constructor
  · intro heq
    by_cases h64 : n < 64
    · have hint := (small_global_int n hn h64)
      have h2 : 2 * (h (n - 1)).natAbs = 7 * (h n).natAbs := by
        have hcast : ((2 * (h (n - 1)).natAbs : Int) : Rat) =
            ((7 * (h n).natAbs : Int) : Rat) := by
          push_cast
          rw [abs_int_cast, abs_int_cast] at heq
          have hmul := congrArg (fun q : Rat => q * 7) heq

          field_simp at hmul
          push_cast at hmul ⊢
          rw [abs_int_cast, abs_int_cast]
          exact hmul
        have h3 : (2 * (h (n - 1)).natAbs : Int) = (7 * (h n).natAbs : Int) := by
          exact_mod_cast hcast
        omega
      exact hint.2 h2
    · push Not at h64
      exfalso
      have hlt := global_sq_strict n h64
      linarith [heq, hlt]
  · intro hn15
    subst hn15
    have h14 : h 14 = -7 := by decide
    have h15 : h 15 = -2 := by decide
    norm_num [h14, h15]

/-- Pointwise failure at k = 1, i = 0, n = 1 (Part 2, refutation part). -/
theorem conjecture_5_6_pointwise_k1_false :
    ¬ ((Ck 1 : Rat) * |(h (2 ^ 1 * (1 : Nat) + 0) : Rat)| <=
      |(h (2 ^ 1 * (1 : Nat) + 0 + 1) : Rat)|) := by
  have h2 : h 2 = -1 := by decide
  have h3 : h 3 = 0 := by decide
  norm_num [Ck, h2, h3]

/-- Opposite-sign two-step bound at 64m+1. -/
lemma two_step_opp (m : Nat) (hm : 3 <= m)
    (hopp : t (m - 1) ≠ t m) :
    (4238173174299714643 : Rat) / 5495513545208280483 * |(h (64 * m) : Rat)| <=
      |(h (64 * m + 1) : Rat)| := by
  have hzne : |(h (64 * m) : Rat)| ≠ 0 := by
    have hne : h (64 * m) ≠ 0 := by
      have h1 : h (2 * (32 * m)) ≠ 0 := h_even_ne (32 * m) (by omega)
      have e : 2 * (32 * m) = 64 * m := by ring
      rwa [e] at h1
    rw [abs_ne_zero]; exact_mod_cast hne
  have hdpos : (0 : Rat) < |(h (64 * m) : Rat)| := abs_pos.mpr (by
    have hne : h (64 * m) ≠ 0 := by
      have h1 : h (2 * (32 * m)) ≠ 0 := h_even_ne (32 * m) (by omega)
      have e : 2 * (32 * m) = 64 * m := by ring
      rwa [e] at h1
    exact_mod_cast hne)
  have hr : |(h (64 * m + 1) : Rat)| = |zQ (32 * m + 1)| * |(h (64 * m) : Rat)| := by
    have h := odd_ratio (32 * m) (by omega)
    have e1 : 2 * (32 * m) + 1 = 64 * m + 1 := by ring
    have e2 : 2 * (32 * m) = 64 * m := by ring
    rw [e1, e2] at h
    exact h
  have hsucc : zQ (32 * m + 1) = -1 / (zQ (32 * m) + (t (32 * m) : Rat)) :=
    zQ_succ (32 * m) (by omega)
  have ht32 : t (32 * m) = t m := by
    have h1 : t (32 * m + 0) = t m * t 0 := t_block m 0 (by norm_num)
    simp [t_zero] at h1
    rw [h1]
  have hmem := zQ_block_mem m (by omega)
  have hsignz : (0 : Rat) < zQ (32 * m) ∨ zQ (32 * m) < 0 := by
    by_cases hh : t (m - 1) = 1
    · left
      have e1 : (Jends (decide (t (m - 1) = 1))).1 = JL := by simp [Jends, hh]
      rw [e1] at hmem
      have hJL : (0 : Rat) < JL := by norm_num [JL]
      linarith [hmem.1]
    · right
      have hk1 : t (m - 1) = -1 := by
        rcases t_pm_one (m - 1) with h1 | h1
        · exact absurd h1 hh
        · exact h1
      have e2 : (Jends (decide (t (m - 1) = 1))).2 = -JL := by simp [Jends, hh, JL]
      rw [e2] at hmem
      have hJL : (0 : Rat) < JL := by norm_num [JL]
      linarith [hmem.2]
  have hzabs : |zQ (32 * m)| <= JU := by
    by_cases hh : t (m - 1) = 1
    · have e1 : (Jends (decide (t (m - 1) = 1))).1 = JL := by simp [Jends, hh]
      have e2 : (Jends (decide (t (m - 1) = 1))).2 = JU := by simp [Jends, hh]
      rw [e1, e2] at hmem
      rw [abs_of_pos (by linarith [hmem.1, show (0 : Rat) < JL by norm_num [JL]] : (0 : Rat) < zQ (32 * m))]
      have hJU : JL <= JU := by norm_num [JL, JU]
      linarith [hmem.2]
    · have e1 : (Jends (decide (t (m - 1) = 1))).1 = -JU := by simp [Jends, hh]
      have e2 : (Jends (decide (t (m - 1) = 1))).2 = -JL := by simp [Jends, hh, JL]
      rw [e1, e2] at hmem
      have hneg : zQ (32 * m) < 0 := by
        have hJL : (0 : Rat) < JL := by norm_num [JL]
        linarith [hmem.2]
      rw [abs_of_neg hneg]
      linarith [hmem.1]
  have hoppq : (t (32 * m) : Rat) = -((t (m - 1) : Rat)) ∨ (t (32 * m) : Rat) = (t (m - 1) : Rat) := by
    rw [ht32]
    left
    have h1 : t m = - t (m - 1) := by
      rcases t_pm_one m with hm1 | hm1 <;> rcases t_pm_one (m - 1) with hm2 | hm2 <;> simp_all
    rw [h1]
    push_cast
    ring
  -- t_{32m} and z_{32m} have opposite signs in the opposite case.
  have hsum : |zQ (32 * m) + (t (32 * m) : Rat)| < 1 := by
    rw [ht32]
    have htm : t m = 1 ∨ t m = -1 := t_pm_one m
    have htm1 : t (m - 1) = 1 ∨ t (m - 1) = -1 := t_pm_one (m - 1)
    have hopp' : t m = - t (m - 1) := by
      rcases htm with h1 | h1 <;> rcases htm1 with h2 | h2 <;> simp_all
    rcases hsignz with hpos | hneg
    · have hsgn1 : t (m - 1) = 1 := by
        by_contra hc
        have hk1 : t (m - 1) = -1 := by
          rcases htm1 with h1 | h1
          · exact absurd h1 hc
          · exact h1
        have e2 : (Jends (decide (t (m - 1) = 1))).2 = -JL := by simp [Jends, hk1, JL]
        rw [e2] at hmem
        have hJL : (0 : Rat) < JL := by norm_num [JL]
        linarith [hmem.2]
      have htmv : t m = -1 := by rw [hopp', hsgn1]
      rw [htmv]
      push_cast
      have hz2 : zQ (32 * m) <= JU := by
        have h1 : |zQ (32 * m)| = zQ (32 * m) := abs_of_pos hpos
        linarith [hzabs, h1]
      rw [abs_of_neg (by
        have hJU : JU < 1 := by norm_num [JU]
        linarith [hz2, hJU] : zQ (32 * m) + (-1 : Rat) < 0)]
      linarith [hpos]
    · have hsgn1 : t (m - 1) = -1 := by
        by_contra hc
        have hk1 : t (m - 1) = 1 := by
          rcases htm1 with h1 | h1
          · exact h1
          · exact absurd h1 hc
        have e1 : (Jends (decide (t (m - 1) = 1))).1 = JL := by simp [Jends, hk1]
        rw [e1] at hmem
        have hJL : (0 : Rat) < JL := by norm_num [JL]
        linarith [hmem.1]
      have htmv : t m = 1 := by rw [hopp', hsgn1]; norm_num
      rw [htmv]
      push_cast
      have hz2 : -JU <= zQ (32 * m) := by
        have h1 : |zQ (32 * m)| = -zQ (32 * m) := abs_of_neg hneg
        linarith [hzabs, h1]
      rw [abs_of_pos (by
        have hJU : JU < 1 := by norm_num [JU]
        linarith [hz2, hJU] : (0 : Rat) < zQ (32 * m) + 1)]
      have hJU : JU < 1 := by norm_num [JU]
      have h1 : -JU <= zQ (32 * m) := by
        have e1 : (Jends (decide (t (m - 1) = 1))).1 = -JU := by simp [Jends, hsgn1]
        rw [e1] at hmem
        exact hmem.1
      linarith [h1, hneg]
  have hB6lt1 : (4238173174299714643 : Rat) / 5495513545208280483 < 1 := by norm_num
  have hdenne : zQ (32 * m) + (t (32 * m) : Rat) ≠ 0 := by
    have h1 : zQ (32 * m) + (t (32 * m) : Rat) ≠ 0 := by
      have h2 := zQ_add_t_ne (32 * m) (by omega)
      exact h2
    exact h1
  have hzsucc : (1 : Rat) < |zQ (32 * m + 1)| := by
    rw [hsucc, abs_div]
    have hpos : (0 : Rat) < |zQ (32 * m) + (t (32 * m) : Rat)| := abs_pos.mpr hdenne
    have h1' : |(-1 : Rat)| = (1 : Rat) := by norm_num
    rw [h1', one_lt_div hpos]
    exact hsum
  rw [hr]
  have h2 : (4238173174299714643 : Rat) / 5495513545208280483 * |(h (64 * m) : Rat)| <=
      |(h (64 * m) : Rat)| := by
    have hnonneg : (0 : Rat) <= |(h (64 * m) : Rat)| := abs_nonneg _
    have hle : (4238173174299714643 : Rat) / 5495513545208280483 <= 1 := le_of_lt hB6lt1
    calc (4238173174299714643 : Rat) / 5495513545208280483 * |(h (64 * m) : Rat)|
        <= 1 * |(h (64 * m) : Rat)| := mul_le_mul_of_nonneg_right hle hnonneg
      _ = |(h (64 * m) : Rat)| := one_mul _
  have h3 : |(h (64 * m) : Rat)| <= |zQ (32 * m + 1)| * |(h (64 * m) : Rat)| := by
    have hle : (1 : Rat) <= |zQ (32 * m + 1)| := le_of_lt hzsucc
    calc |(h (64 * m) : Rat)| = 1 * |(h (64 * m) : Rat)| := (one_mul _).symm
      _ <= |zQ (32 * m + 1)| * |(h (64 * m) : Rat)| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  exact le_trans h2 h3

/-- Odd-index z bound at least Bev. -/
lemma zAbs_ge_Bev_of_odd (j : Nat) (hj : 33 <= j) (hodd : Odd j) :
    (153016959022339 : Rat) / 209747159176901 <= |zQ j| := by
  obtain ⟨k, s, hk, hs, hjeq⟩ : ∃ k s : Nat, 1 <= k ∧ s < 32 ∧ j = 32 * k + s := by
    refine ⟨j / 32, j % 32, by omega, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  obtain ⟨i, hi⟩ : ∃ i, s = 2 * i + 1 := by
    have hsodd : Odd s := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨s / 2, by omega⟩



    obtain ⟨i, hi⟩ := hsodd
    exact ⟨i, by omega⟩
  have hi16 : i < 16 := by omega
  have hmem := zQ_mem_loose k s hk hs
  have hcert := cert56_entryOdd (t k = 1) (t (k - 1) = 1) i hi16
  have hden := mobIccZ_den_pos (M := partProd (t k = 1) s)
    (a := (JendsZ (t (k - 1) = 1)).1) (b := (JendsZ (t (k - 1) = 1)).2)
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).dd1_ne
    (certZ_toQ (t k = 1) (t (k - 1) = 1) s hs).dd2_ne
  have hb1 := geAbs_toRat (B := (153016959022339, 209747159176901)) (by norm_num) hden.1 (by
    rw [hi]
    exact hcert.1)
  have hb2 := geAbs_toRat (B := (153016959022339, 209747159176901)) (by norm_num) hden.2 (by
    rw [hi]
    exact hcert.2)
  have hBeq : ((153016959022339 : Int).natAbs : Rat) / ((209747159176901 : Int).natAbs : Rat)
      = (153016959022339 : Rat) / 209747159176901 := by norm_num
  rw [hBeq] at hb1 hb2
  rw [hjeq]
  exact abs_le_of_mem hmem (by norm_num) hb1 hb2 (loose_sign (t k = 1) (t (k - 1) = 1) s hs)

/-- Tail bound at a fixed listed k for large arguments. -/
lemma tail_large (k n : Nat) (hk : 1 <= k) (hk7 : k <= 7)
    (hM : 192 <= 2 ^ k * n ∨ (k <= 5 ∧ 64 <= 2 ^ k * n)) :
    (Bk k : Rat) * |(h (2 ^ k * n) : Rat)| <= |(h (2 ^ k * n + 1) : Rat)| := by
  interval_cases k
  · have hstep := odd_step_B1 (2 ^ 1 * n) (by omega)
    have e : (2 : Nat) ^ 1 * n = 2 * n := by norm_num
    rw [e] at hstep
    simpa [Bk] using hstep
  · have hn16 : 16 <= n := by rcases hM with h | h <;> omega
    have eM : (2 : Nat) ^ 2 * n = 2 * (2 * n) := by ring
    have hz := zAbs_ge_Bev_of_odd (2 * n + 1) (by omega) (by exact ⟨n, by ring⟩)
    have hstep := odd_mul_of_even (m := 2 * n) (by omega) hz
    rw [eM] at ⊢
    have e1 : 2 * (2 * n) + 1 = 2 * (2 * n) + 1 := rfl
    simpa [Bk] using hstep
  · have hn8 : 8 <= n := by rcases hM with h | h <;> omega
    have eM : (2 : Nat) ^ 3 * n = 2 * (4 * n) := by ring
    have hz := zAbs_ge_Bev_of_odd (4 * n + 1) (by omega) (by exact ⟨2 * n, by ring⟩)
    have hstep := odd_mul_of_even (m := 4 * n) (by omega) hz
    rw [eM] at ⊢
    simpa [Bk] using hstep
  · have hM64 : 64 <= 2 ^ 4 * n := by rcases hM with h | h | h <;> omega
    have hres : (2 ^ 4 * n) % 32 = 0 ∨ (2 ^ 4 * n) % 32 = 16 := by omega
    have h4 := odd_step_B4 (2 ^ 4 * n) hM64 hres
    have e : (2 : Nat) ^ 4 * n = 16 * n := by norm_num
    rw [e] at h4 ⊢
    simpa [Bk] using h4
  · have hM64 : 64 <= 2 ^ 5 * n := by rcases hM with h | h | h <;> omega
    have hres : (2 ^ 5 * n) % 32 = 0 ∨ (2 ^ 5 * n) % 32 = 16 := by omega
    have h4 := odd_step_B4 (2 ^ 5 * n) hM64 hres
    have e : (2 : Nat) ^ 5 * n = 32 * n := by norm_num
    rw [e] at h4 ⊢
    simpa [Bk] using h4
  · have hn3 : 3 <= n := by
      rcases hM with h | h
      · have e : (2 : Nat) ^ 6 * n = 64 * n := by norm_num
        omega
      · omega
    by_cases heq : t (n - 1) = t n
    · have hstep := two_step_B6 n hn3 heq
      have e : (2 : Nat) ^ 6 * n = 64 * n := by norm_num

      simpa [Bk] using hstep
    · have hstep := two_step_opp n hn3 heq
      have e : (2 : Nat) ^ 6 * n = 64 * n := by norm_num

      simpa [Bk] using hstep
  · have hn2 : 2 <= n := by
      rcases hM with h | h
      · have e : (2 : Nat) ^ 7 * n = 128 * n := by norm_num
        omega
      · omega
    by_cases heq : t (2 * n - 1) = t (2 * n)
    · have hstep := two_step_B6 (2 * n) (by omega) heq
      have e : (2 : Nat) ^ 7 * n = 64 * (2 * n) := by ring
      rw [e]
      simpa [Bk] using hstep
    · have hstep := two_step_opp (2 * n) (by omega) heq
      have e : (2 : Nat) ^ 7 * n = 64 * (2 * n) := by ring
      rw [e]
      simpa [Bk] using hstep

/-- Pointwise bounds at i = 0 for the remaining listed k (Part 2). -/
theorem conjecture_5_6_pointwise_listed :
    ∀ k : Nat, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ->
      ∀ n : Nat, (Ck k : Rat) * |(h (2 ^ k * n + 0) : Rat)| <=
        |(h (2 ^ k * n + 0 + 1) : Rat)| := by
  intro k hk n
  have hk2 : 2 ≤ k := by omega
  have hk7 : k ≤ 7 := by omega
  simp only [Nat.add_zero]
  by_cases hn : Nk k ≤ n
  · have ht := tail_large k n (by omega) (by omega) (by
      interval_cases k <;> norm_num [Nk] at hn ⊢ <;> omega)
    exact le_trans (mul_le_mul_of_nonneg_right (show Ck k ≤ Bk k by
      interval_cases k <;> norm_num [Ck, Bk]) (abs_nonneg _)) ht
  rw [abs_int_cast, abs_int_cast]
  by_cases h128 : 2 ^ k * n = 128
  · have hc : Ck k = 52071130 / 67519091 := by
      interval_cases k <;> norm_num [Nk, Ck] at hn h128 ⊢ <;> omega
    have hv : (h 128).natAbs = 67519091 ∧ (h 129).natAbs = 52071130 := by decide +kernel
    rw [h128, hc]
    norm_num [hv.1, hv.2]
  have hint := small_pointwise_int k n (by omega) (by omega) (by
    interval_cases k <;> norm_num [Nk] at hn h128 ⊢ <;> omega) (by omega)
  interval_cases k <;> norm_num [Ck] at hint ⊢ <;>
    (have hh := (Nat.cast_le (α := Rat)).mpr hint; simp only [Nat.cast_mul, Nat.cast_ofNat] at hh; rw [abs_int_cast, abs_int_cast]; linarith)
/-- Strict rational tail bounds (Part 3a). -/
theorem conjecture_5_6_tail_strict :
    ∀ k : Nat, 1 <= k -> k <= 7 ->
      (Ck k : Rat) < (Bk k : Rat) ∧
      ∀ n : Nat, Nk k <= n ->
        (Bk k : Rat) * |(h (2 ^ k * n) : Rat)| <= |(h (2 ^ k * n + 1) : Rat)| := by
  intro k hk hk7
  constructor
  · interval_cases k <;> simp [Ck, Bk] <;> norm_num
  · intro n hn
    exact tail_large k n hk hk7 (by interval_cases k <;> norm_num [Nk] at hn ⊢ <;> omega)
/-- Genuine liminf refutations over EReal (Part 3b). -/
theorem conjecture_5_6_liminf_listed_false :
    ∀ k : Nat, 1 <= k -> k <= 7 ->
      (((Ck k : Real) : EReal) <
        Filter.liminf (fun n : Nat =>
          ((|(h (2 ^ k * n + 1) : Real)| / |(h (2 ^ k * n) : Real)|) : EReal))
          Filter.atTop) ∧
      (Filter.liminf (fun n : Nat =>
          ((|(h (2 ^ k * n + 1) : Real)| / |(h (2 ^ k * n) : Real)|) : EReal))
          Filter.atTop ≠ ((Ck k : Real) : EReal)) := by
  intro k hk hk7
  obtain ⟨hCB, htail⟩ := conjecture_5_6_tail_strict k hk hk7
  have hev : ∀ᶠ n : Nat in Filter.atTop,
      ((Bk k : Real) : EReal) <=
        ((|(h (2 ^ k * n + 1) : Real)| / |(h (2 ^ k * n) : Real)|) : EReal) := by
    rw [Filter.eventually_atTop]
    refine ⟨Nk k, fun n hn => ?_⟩
    have hrat := htail n hn
    have hne : h (2 ^ k * n) ≠ 0 := by
      have hM : 1 <= 2 ^ k * n := by
        have h1 : 1 <= 2 ^ k := Nat.one_le_two_pow
        have h2 : 1 <= n := by
          interval_cases k <;> simp [Nk] at hn ⊢ <;> omega
        calc (1 : Nat) = 1 * 1 := by norm_num
          _ <= 2 ^ k * n := Nat.mul_le_mul h1 h2
      have h3 : 2 ^ k * n ≠ 3 := by
        have hge : 64 <= 2 ^ k * n := by
          interval_cases k <;> simp [Nk] at hn ⊢ <;> norm_num at hn ⊢ <;> omega
        omega
      exact h_ne_of_ne_zero_three _ (by omega) h3
    have hneR : |(h (2 ^ k * n) : Real)| ≠ 0 := by
      rw [abs_ne_zero]
      exact_mod_cast hne
    have hposR : (0 : Real) < |(h (2 ^ k * n) : Real)| := abs_pos.mpr (by exact_mod_cast hne)
    have hratR : (Bk k : Real) * |(h (2 ^ k * n) : Real)| <= |(h (2 ^ k * n + 1) : Real)| := by
      have h1 : ((Bk k * |(h (2 ^ k * n) : Rat)| : Rat) : Real) <=
          ((|(h (2 ^ k * n + 1) : Rat)| : Rat) : Real) := by exact_mod_cast hrat
      push_cast at h1






      exact h1
    have hdivR : (Bk k : Real) <= |(h (2 ^ k * n + 1) : Real)| / |(h (2 ^ k * n) : Real)| := by
      rw [le_div_iff₀ hposR]
      linarith [hratR]
    exact EReal.coe_le_coe_iff.mpr hdivR
  have hlim : ((Bk k : Real) : EReal) <=
      Filter.liminf (fun n : Nat =>
        ((|(h (2 ^ k * n + 1) : Real)| / |(h (2 ^ k * n) : Real)|) : EReal))
        Filter.atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) hev
  have hCBreal : (Ck k : Real) < (Bk k : Real) := by exact_mod_cast hCB
  have hlt : ((Ck k : Real) : EReal) < ((Bk k : Real) : EReal) :=
    EReal.coe_lt_coe_iff.mpr hCBreal
  refine ⟨lt_of_lt_of_le hlt hlim, ?_⟩
  intro heq
  rw [← heq] at hlt
  exact lt_irrefl _ (lt_of_lt_of_le hlt hlim)

end LU2109
