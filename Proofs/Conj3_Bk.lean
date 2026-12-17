import Proofs.MuDiv_UpperA2
import Proofs.MuDiv_GenSeg
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# Conjecture 3 存在性：参数与 B_κ 路径段（Conj3_Bk）

蓝图 §0、§1.1、§3.2：`Conj3Params`/`conj3_facts`、下降段
`descentStep`/`bkDescent`、`bkLower`（j ≤ κ）、`bkPath`（j>κ reverse），
端点、段长、非空、链、值域、nodup。
-/

namespace Leaper

structure Conj3Params (a b : ℕ) where
  d : ℕ
  α : ℕ
  r : ℕ
  k : ℕ
  n : ℕ
  hd   : d = b - a
  hα   : α = b / d
  hk   : α = 2 * k
  hk1  : 1 ≤ k
  hα2  : 2 ≤ α
  hb   : b = α * d + r
  ha   : a = (α - 1) * d + r
  hr   : r < d
  hcop : Nat.Coprime r d
  hn   : n = 2 * α * b - d

namespace Conj3Params

variable {a b : ℕ} (P : Conj3Params a b)

theorem hdpos : 0 < P.d := by
  have h1 : P.r < P.d := P.hr
  by_contra h
  push_neg at h
  omega

theorem hb_eq : b = a + P.d := by
  have hα2 : 2 ≤ P.α := P.hα2
  have hcoef : P.α * P.d = (P.α - 1) * P.d + P.d := by
    have hα1 : P.α - 1 + 1 = P.α := by omega
    conv_lhs => rw [← hα1]
    ring
  have h1 : b = P.α * P.d + P.r := P.hb
  have h2 : a = (P.α - 1) * P.d + P.r := P.ha
  omega

theorem hb2k : b = 2 * P.k * P.d + P.r := by
  have h1 : b = P.α * P.d + P.r := P.hb
  have h2 : P.α = 2 * P.k := P.hk
  have hmul : P.α * P.d = (2 * P.k) * P.d := congrArg (fun x => x * P.d) h2
  have hdist : (2 * P.k) * P.d = 2 * P.k * P.d := by ring
  omega

theorem ha2k : a = (2 * P.k - 1) * P.d + P.r := by
  have h1 : a = (P.α - 1) * P.d + P.r := P.ha
  have h2 : P.α = 2 * P.k := P.hk
  have h3 : P.α - 1 = 2 * P.k - 1 := by omega
  have hmul : (P.α - 1) * P.d = (2 * P.k - 1) * P.d := congrArg (fun x => x * P.d) h3
  omega

theorem hn4 : P.n = 4 * P.k * b - P.d := by
  have h1 : P.n = 2 * P.α * b - P.d := P.hn
  have h2 : P.α = 2 * P.k := P.hk
  have hmul : P.α * b = (2 * P.k) * b := congrArg (fun x => x * b) h2
  have h3 : 2 * (2 * P.k) * b = 4 * P.k * b := by ring
  have h4 : 2 * P.α * b = 2 * (P.α * b) := by ring
  have h5 : 2 * (2 * P.k) * b = 2 * ((2 * P.k) * b) := by ring
  omega

theorem ha_mod : a % P.d = P.r := by
  have h1 : a = (P.α - 1) * P.d + P.r := P.ha
  have h2 : a % P.d = ((P.α - 1) * P.d + P.r) % P.d :=
    congrArg (fun x => x % P.d) h1
  rw [h2, Nat.add_comm ((P.α - 1) * P.d) P.r, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt P.hr]

theorem hb_mod : b % P.d = P.r := by
  have h1 : b = P.α * P.d + P.r := P.hb
  have h2 : b % P.d = (P.α * P.d + P.r) % P.d :=
    congrArg (fun x => x % P.d) h1
  rw [h2, Nat.add_comm (P.α * P.d) P.r, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt P.hr]

theorem hαge {κ : ℕ} (hκ : κ ≤ P.k) : 2 * κ ≤ P.α := by
  have h1 : P.α = 2 * P.k := P.hk
  omega

theorem ha_ge {κ : ℕ} (hκ : κ ≤ P.k) (hκ1 : 1 ≤ κ) : (2 * κ - 1) * P.d ≤ a := by
  have hle : (2 * κ - 1) * P.d ≤ (P.α - 1) * P.d := by
    apply Nat.mul_le_mul_right
    have h1 : P.α = 2 * P.k := P.hk
    omega
  have h2 : a = (P.α - 1) * P.d + P.r := P.ha
  omega

theorem hb_gt {κ : ℕ} (hκ : κ ≤ P.k) (hκ1 : 1 ≤ κ) : κ * P.d < b := by
  have hdpos : 0 < P.d := P.hdpos
  have hlt : κ * P.d < P.α * P.d := by
    apply Nat.mul_lt_mul_of_pos_right _ hdpos
    have h1 : P.α = 2 * P.k := P.hk
    omega
  have h2 : b = P.α * P.d + P.r := P.hb
  omega

theorem h2κa_ge {κ : ℕ} (hκ : κ ≤ P.k) (hκ1 : 1 ≤ κ) :
    (2 * κ - 1) * b ≤ 2 * κ * a := by
  have hbe : b = a + P.d := P.hb_eq
  have hmul := congrArg (fun x => (2 * κ - 1) * x) hbe
  have hdist : (2 * κ - 1) * (a + P.d) =
      (2 * κ - 1) * a + (2 * κ - 1) * P.d := by ring
  have h2 : 2 * κ * a = (2 * κ - 1) * a + a := by
    have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
    conv_lhs => rw [e1]
    ring
  have h3 : (2 * κ - 1) * P.d ≤ a := ha_ge P hκ hκ1
  omega

theorem hC_id {κ : ℕ} (hκ : κ ≤ P.k) (hκ1 : 1 ≤ κ) :
    2 * κ * a = (2 * κ - 1) * b + ((P.α - 2 * κ) * P.d + P.r) := by
  have hbe : b = a + P.d := P.hb_eq
  have hmul := congrArg (fun x => (2 * κ - 1) * x) hbe
  have hdist : (2 * κ - 1) * (a + P.d) =
      (2 * κ - 1) * a + (2 * κ - 1) * P.d := by ring
  have h2 : 2 * κ * a = (2 * κ - 1) * a + a := by
    have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
    conv_lhs => rw [e1]
    ring
  have h3 : a = (P.α - 1) * P.d + P.r := P.ha
  have h4 : P.α - 1 = (2 * κ - 1) + (P.α - 2 * κ) := by
    have h5 : P.α = 2 * P.k := P.hk
    omega
  have h5 : (P.α - 1) * P.d = (2 * κ - 1) * P.d + (P.α - 2 * κ) * P.d := by
    conv_lhs => rw [h4]
    ring
  omega

end Conj3Params

theorem conj3_facts (hab : a < b) (hb2 : b < 2 * a)
    (hcop : Nat.Coprime a b) (hev : b / (b - a) % 2 = 0) :
    Nonempty (Conj3Params a b) := by
  have hdpos : 0 < b - a := by omega
  have hb : b = (b / (b - a)) * (b - a) + b % (b - a) := by
    have h := (Nat.div_add_mod b (b - a)).symm
    have hcomm : (b - a) * (b / (b - a)) = (b / (b - a)) * (b - a) :=
      Nat.mul_comm _ _
    omega
  have hr : b % (b - a) < b - a := Nat.mod_lt _ hdpos
  have hαpos : b / (b - a) ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp only [zero_mul, zero_add] at hb
    have hlt : b % (b - a) < b - a := hr
    have heq : b % (b - a) = b := hb.symm
    omega
  have hcoef : (b / (b - a)) * (b - a) =
      ((b / (b - a)) - 1) * (b - a) + (b - a) := by
    have h1 : (b / (b - a)) - 1 + 1 = b / (b - a) :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hαpos)
    conv_lhs => rw [← h1]
    ring
  have ha : a = ((b / (b - a)) - 1) * (b - a) + b % (b - a) := by omega
  have hα2 : 2 ≤ b / (b - a) := by
    have hdm : b / (b - a) = 2 * ((b / (b - a)) / 2) + (b / (b - a)) % 2 :=
      (Nat.div_add_mod (b / (b - a)) 2).symm
    have h1 : (b / (b - a)) % 2 = 0 := hev
    have hpos : 0 < b / (b - a) := by omega
    have h2 : 1 ≤ (b / (b - a)) / 2 := by
      by_contra hc
      push_neg at hc
      have h3 : (b / (b - a)) / 2 = 0 := by omega
      rw [h3] at hdm
      simp only [mul_zero, zero_add] at hdm
      omega
    omega
  have hk : b / (b - a) = 2 * ((b / (b - a)) / 2) := by
    have hdm : b / (b - a) = 2 * ((b / (b - a)) / 2) + (b / (b - a)) % 2 :=
      (Nat.div_add_mod (b / (b - a)) 2).symm
    have h1 : (b / (b - a)) % 2 = 0 := hev
    omega
  have hcoprd : Nat.Coprime (b % (b - a)) (b - a) := by
    have h1 : Nat.Coprime (a % (b - a)) (b - a) := coprime_e_d hab hcop
    have hba : b = a + (b - a) := by omega
    have hmod : a % (b - a) = b % (b - a) := by
      have e1 : b % (b - a) = (a + (b - a)) % (b - a) :=
        congrArg (fun x => x % (b - a)) hba
      rw [Nat.add_mod_right] at e1
      exact e1.symm
    rw [hmod] at h1
    exact h1
  refine ⟨{ d := b - a, α := b / (b - a), r := b % (b - a),
            k := (b / (b - a)) / 2,
            n := 2 * (b / (b - a)) * b - (b - a),
            hd := rfl, hα := rfl, hk := hk, hk1 := by
              have hdm : b / (b - a) = 2 * ((b / (b - a)) / 2) +
                  (b / (b - a)) % 2 :=
                (Nat.div_add_mod (b / (b - a)) 2).symm
              have h1 : (b / (b - a)) % 2 = 0 := hev
              have hpos : 0 < b / (b - a) := by omega
              omega,
            hα2 := hα2,
            hb := hb, ha := ha, hr := hr, hcop := hcoprd, hn := rfl }⟩

/-! ## 下降段（j=1 基底） -/

def descentStep (b d u : ℕ) : ℕ → List ℕ
  | 0 => [u, u + b]
  | n + 1 => [u, u - b] ++ descentStep b d (u - d) n

theorem descentStep_length {b d u n : ℕ} :
    (descentStep b d u n).length = 2 * n + 2 := by
  induction n generalizing u with
  | zero => simp [descentStep]
  | succ n ih =>
    simp only [descentStep, List.length_append, List.length_cons,
      List.length_nil]
    rw [ih (u := u - d)]
    ring

theorem descentStep_ne {b d u n : ℕ} : descentStep b d u n ≠ [] := by
  cases n with
  | zero => simp [descentStep]
  | succ n => simp [descentStep]

theorem descentStep_head {b d u n : ℕ} :
    (descentStep b d u n).head? = some u := by
  cases n with
  | zero => simp [descentStep]
  | succ n => simp [descentStep]

theorem descentStep_getLast {b d u n : ℕ} :
    (descentStep b d u n).getLast? = some (u - n * d + b) := by
  induction n generalizing u with
  | zero => simp [descentStep]
  | succ n ih =>
    have hne : descentStep b d (u - d) n ≠ [] := descentStep_ne
    simp only [descentStep]
    rw [List.getLast?_append_of_ne_nil _ hne, ih (u := u - d)]
    congr 1
    have hcoef : (n + 1) * d = d + n * d := by ring
    omega

theorem descentStep_mem {b d u x n : ℕ} (hx : x ∈ descentStep b d u n) :
    (∃ t ≤ n, x = u - t * d) ∨ (∃ t < n, x = u - t * d - b) ∨
      x = u - n * d + b := by
  induction n generalizing u with
  | zero =>
    simp only [descentStep, List.mem_cons, List.mem_singleton,
      List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl ⟨0, le_refl 0, by simp⟩
    · exact Or.inr (Or.inr (by simp))
  | succ n ih =>
    have hsub : ∀ t : ℕ, (u - d) - t * d = u - (t + 1) * d := by
      intro t
      rw [Nat.sub_sub]
      congr 1
      ring
    simp only [descentStep, List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · exact Or.inl ⟨0, by omega, by simp⟩
    · exact Or.inr (Or.inl ⟨0, by omega, by simp⟩)
    · rcases ih hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl
      · exact Or.inl ⟨t + 1, by omega, by rw [hsub t]⟩
      · exact Or.inr (Or.inl ⟨t + 1, by omega, by rw [hsub t]⟩)
      · refine Or.inr (Or.inr ?_)
        rw [hsub n]

theorem mem_descentStep {b d u x n : ℕ} :
    (∃ t ≤ n, x = u - t * d) ∨ (∃ t < n, x = u - t * d - b) ∨
      x = u - n * d + b → x ∈ descentStep b d u n := by
  induction n generalizing u with
  | zero =>
    intro h
    simp only [descentStep, List.mem_cons, List.mem_singleton]
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl
    · have ht0 : t = 0 := by omega
      subst ht0
      simp
    · omega
    · simp
  | succ n ih =>
    have hsub : ∀ t : ℕ, (u - d) - t * d = u - (t + 1) * d := by
      intro t
      rw [Nat.sub_sub]; congr 1; ring
    intro h
    simp only [descentStep, List.mem_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false]
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl
    · cases t with
      | zero => exact Or.inl (by simp)
      | succ t' =>
        refine Or.inr (ih ?_)
        exact Or.inl ⟨t', Nat.succ_le_succ_iff.mp ht, by rw [hsub t']⟩
    · cases t with
      | zero => exact Or.inl (Or.inr (by simp))
      | succ t' =>
        refine Or.inr (ih ?_)
        exact Or.inr (Or.inl ⟨t', Nat.lt_of_succ_lt_succ ht, by rw [hsub t']⟩)
    · refine Or.inr (ih ?_)
      exact Or.inr (Or.inr (by rw [hsub n]))

theorem descentStep_chain {a b d T u n : ℕ} (hbT : b ≤ T) (hbd : b = a + d)
    (hT : ∀ j < n, T ≤ u - j * d) :
    (descentStep b d u n).IsChain (valRel2 a b) := by
  induction n generalizing u with
  | zero =>
    simp only [descentStep]
    rw [List.isChain_pair]
    unfold valRel2
    exact Or.inr (Or.inr (Or.inl rfl))
  | succ n ih =>
    have hu : T ≤ u := by
      have h := hT 0 (by omega)
      simpa using h
    have hbu : b ≤ u := le_trans hbT hu
    have hsub : ∀ t : ℕ, (u - d) - t * d = u - (t + 1) * d := by
      intro t
      rw [Nat.sub_sub]; congr 1; ring
    have hchain_rest : (descentStep b d (u - d) n).IsChain (valRel2 a b) := by
      refine ih ?_
      intro j hj
      rw [hsub j]
      exact hT (j + 1) (by omega)
    simp only [descentStep]
    refine chain_append2 ?_ hchain_rest ?_
    · rw [List.isChain_pair]
      unfold valRel2
      exact Or.inr (Or.inr (Or.inr (by omega)))
    · intro x hx y hy
      have hx' : u - b = x := by
        simp at hx; exact hx
      have hy' : y = u - d := by
        rw [descentStep_head] at hy
        simp at hy; exact hy.symm
      rw [← hx', hy']
      unfold valRel2
      exact Or.inl (by omega)

theorem descentStep_nodup_aux {a b d κ u n : ℕ} (hκ1 : 1 ≤ κ)
    (hbd : b = a + d) (hdpos : 0 < d) (hbpos : 0 < b) (ha1 : 1 ≤ a)
    (hT1 : ∀ j ≤ n, (2 * κ - 1) * b - d ≤ u - j * d)
    (hT2 : ∀ j < n, (2 * κ - 1) * b ≤ u - j * d)
    (hu : u < 2 * κ * a + d)
    (hfin : 2 * κ * b - d ≤ (u - n * d) + b)
    (hfin_gt : u < 2 * κ * b - d)
    (hA : ∀ j < n, u - j * d - b < (2 * κ - 1) * a)
    (hmid : (2 * κ - 1) * a ≤ (2 * κ - 1) * b - d) :
    (descentStep b d u n).Nodup := by
  have hTge : b ≤ (2 * κ - 1) * b := by
    conv_lhs => rw [← Nat.one_mul b]
    apply Nat.mul_le_mul_right
    omega
  induction n generalizing u with
  | zero =>
    simp only [descentStep]
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact fun hcon => absurd hcon (ne_of_lt (show u < u + b by omega))
  | succ n ih =>
    have hsub : ∀ t : ℕ, (u - d) - t * d = u - (t + 1) * d := by
      intro t
      rw [Nat.sub_sub]; congr 1; ring
    have huT : (2 * κ - 1) * b ≤ u := by
      have h := hT2 0 (by omega)
      simpa using h
    have hbu : b ≤ u := le_trans hTge huT
    have hT1' : ∀ j ≤ n, (2 * κ - 1) * b - d ≤ (u - d) - j * d := by
      intro j hj
      rw [hsub j]
      exact hT1 (j + 1) (by omega)
    have hT2' : ∀ j < n, (2 * κ - 1) * b ≤ (u - d) - j * d := by
      intro j hj
      rw [hsub j]
      exact hT2 (j + 1) (by omega)
    have hfin' : 2 * κ * b - d ≤ ((u - d) - n * d) + b := by
      have h2 : (u - d) - n * d = u - (n + 1) * d := hsub n
      omega
    have hA' : ∀ j < n, (u - d) - j * d - b < (2 * κ - 1) * a := by
      intro j hj
      rw [hsub j]
      exact hA (j + 1) (by omega)
    have hrest :
        (descentStep b d (u - d) n).Nodup :=
      ih hT1' hT2' (by omega) hfin' (by omega) hA'
    simp only [descentStep]
    rw [List.nodup_append]
    refine ⟨?_, hrest, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact fun hcon => absurd hcon (ne_of_lt (show u < u - b by omega))
    · intro x hx y hy hxy
      have hmem := descentStep_mem (b := b) (d := d) (u := u - d) (x := y) (n := n) hy
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      rcases hx with hx1 | hx1
      · rw [hx1] at hxy
        rcases hmem with ⟨t, ht, htx⟩ | ⟨t, ht, htx⟩ | htx
        · omega
        · have h2 : (u - d) - t * d - b = u - (t + 1) * d - b := by rw [← hsub t]
          omega
        · have h2 : (u - d) - n * d + b = u - (n + 1) * d + b := by rw [← hsub n]
          have h4 : (2 * κ - 1) * b - d ≤ u - (n + 1) * d := hT1 (n + 1) le_rfl
          have h6 : (2 * κ - 1) * b + b = 2 * κ * b := by
            have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
            conv_rhs => rw [e1]
            ring
          omega
      · rw [hx1] at hxy
        rcases hmem with ⟨t, ht, htx⟩ | ⟨t, ht, htx⟩ | htx
        · have h1 : (2 * κ - 1) * b - d ≤ u - (t + 1) * d := hT1 (t + 1) (by omega)
          have h2 : (u - d) - t * d = u - (t + 1) * d := hsub t
          have h3raw := hA 0 (by omega)
          have h3 : u - b < (2 * κ - 1) * a := by simpa using h3raw
          omega
        · have h5 : (u - d) - t * d - b < (2 * κ - 1) * a := by
            have h6 := hA (t + 1) (by omega)
            have h7 : (u - d) - t * d - b = u - (t + 1) * d - b := by rw [← hsub t]
            omega
          have h4 : (2 * κ - 1) * b - d ≤ u - (t + 1) * d := hT1 (t + 1) (by omega)
          have htd : (t + 1) * d = t * d + d := by ring
          have hlt2 : (u - d) - t * d - b < u - b := by
            have hle3 : (u - d) - t * d ≤ u - d := Nat.sub_le _ _
            by_cases hbW : b ≤ (u - d) - t * d
            · have hs1 : (u - d) - t * d - b ≤ u - d - b :=
                Nat.sub_le_sub_right hle3 b
              have hs2 : u - d - b < u - b := by omega
              omega
            · push_neg at hbW
              have hs1 : (u - d) - t * d - b = 0 := by omega
              have hT20 : (2 * κ - 1) * b ≤ u - d := by
                have h := hT2' 0 (by omega)
                simpa using h
              omega
          omega
        · have h2 : (u - d) - n * d + b = u - (n + 1) * d + b := by rw [← hsub n]
          have h4 : (2 * κ - 1) * b - d ≤ u - (n + 1) * d := hT1 (n + 1) le_rfl
          have h6 : (2 * κ - 1) * b + b = 2 * κ * b := by
            have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
            conv_rhs => rw [e1]
            ring
          have s1 : (2 * κ - 1) * b - d + b ≤ u - (n + 1) * d + b :=
            Nat.add_le_add_right h4 b
          have e3 : u - (n + 1) * d + b = y := by rw [← h2]; exact htx.symm
          have h8 : 2 * κ * b - d ≤ y := by
            have e1 : (2 * κ - 1) * b - d + b = 2 * κ * b - d := by omega
            omega
          have h9 : y = u - b := hxy.symm
          have h10 : u - b + b = u := by omega
          omega

def descentL (κ i a b d : ℕ) : ℕ :=
  ((2 * κ * a + i - (2 * κ - 1) * b) / d) + 1

def bkDescent (κ i a b d : ℕ) : List ℕ :=
  descentStep b d (2 * κ * a + i) (descentL κ i a b d)

def descentLen (κ i a b d : ℕ) : ℕ :=
  2 * (((2 * κ * a + i - (2 * κ - 1) * b) / d) + 1) + 2

theorem bkDescent_length {κ i a b d : ℕ} :
    (bkDescent κ i a b d).length = descentLen κ i a b d := by
  unfold bkDescent descentLen descentL
  rw [descentStep_length]

theorem bkDescent_ne {κ i a b d : ℕ} : bkDescent κ i a b d ≠ [] :=
  descentStep_ne

theorem bkDescent_head {κ i a b d : ℕ} :
    (bkDescent κ i a b d).head? = some (2 * κ * a + i) :=
  descentStep_head

theorem bkDescent_getLast_step {κ i a b d : ℕ} :
    (bkDescent κ i a b d).getLast? =
      some ((2 * κ * a + i) - descentL κ i a b d * d + b) :=
  descentStep_getLast

theorem descentL_bounds {a b d : ℕ} (hdpos : 0 < d) {κ i : ℕ}
    (hT : 1 ≤ (2 * κ - 1) * b)
    (hC : (2 * κ - 1) * b ≤ 2 * κ * a + i) :
    ((2 * κ - 1) * b - d ≤ (2 * κ * a + i) - descentL κ i a b d * d ∧
      (2 * κ * a + i) - descentL κ i a b d * d < (2 * κ - 1) * b) ∧
    (∀ j < descentL κ i a b d,
      (2 * κ - 1) * b ≤ (2 * κ * a + i) - j * d) ∧
    (∀ j ≤ descentL κ i a b d,
      (2 * κ - 1) * b - d ≤ (2 * κ * a + i) - j * d) := by
  have hL : descentL κ i a b d = ((2 * κ * a + i - (2 * κ - 1) * b) / d) + 1 := rfl
  set u := 2 * κ * a + i with hu_def
  set T := (2 * κ - 1) * b with hT_def
  set q := (u - T) / d with hq_def
  have huT : T ≤ u := hC
  have hdecomp : u - T = d * q + (u - T) % d := (Nat.div_add_mod (u - T) d).symm
  have hmodlt : (u - T) % d < d := Nat.mod_lt _ hdpos
  have hLd : descentL κ i a b d * d = q * d + d := by
    have e1 : (q + 1) * d = q * d + d := by ring
    have e2 : descentL κ i a b d * d = (q + 1) * d := by rw [hL]
    rw [e2, e1]
  have hwL : u - descentL κ i a b d * d = T + (u - T) % d - d := by
    have e3 : u - T = q * d + (u - T) % d := by
      rw [Nat.mul_comm d q] at hdecomp; exact hdecomp
    rw [hLd]
    omega
  have hwLlt : u - descentL κ i a b d * d < T := by
    have hm : (u - T) % d < d := hmodlt
    have h2 : T + (u - T) % d < T + d := Nat.add_lt_add_left hm T
    rw [hwL]
    omega
  have hwLge : T - d ≤ u - descentL κ i a b d * d := by
    rw [hwL]
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact hwLge
  · exact hwLlt
  · intro j hj
    have hjq : j ≤ q := by rw [hL] at hj; omega
    have hle : j * d ≤ q * d := Nat.mul_le_mul_right d hjq
    have e3 : u - T = q * d + (u - T) % d := by
      rw [Nat.mul_comm d q] at hdecomp; exact hdecomp
    omega
  · intro j hj
    have hle : j * d ≤ descentL κ i a b d * d := Nat.mul_le_mul_right d hj
    have hwL' : u - descentL κ i a b d * d = T + (u - T) % d - d := hwL
    omega
theorem bkDescent_getLast {a b : ℕ} (P : Conj3Params a b) {κ i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hi : i < P.d) :
    (bkDescent κ i a b P.d).getLast? =
      some (2 * κ * a + (2 * κ - 1) * P.d + (i + P.r) % P.d) := by
  have hdpos : 0 < P.d := P.hdpos
  have hC : (2 * κ - 1) * b ≤ 2 * κ * a + i := by
    have h := P.h2κa_ge hκ hκ1
    omega
  obtain ⟨⟨hw1, hw2⟩, -, -⟩ := descentL_bounds hdpos (by
    have hbpos : 0 < b := by
      have hbe : b = a + P.d := P.hb_eq
      omega
    exact Nat.mul_pos (by omega) hbpos) hC
  rw [bkDescent_getLast_step]
  congr 1
  set wL := (2 * κ * a + i) - descentL κ i a b P.d * P.d with hwL_def
  set pos := (wL + b) - (2 * κ * a + (2 * κ - 1) * P.d) with hpos_def
  have hb2k : b = 2 * P.k * P.d + P.r := P.hb2k
  have hbe : b = a + P.d := P.hb_eq
  have hcoef1 : (2 * κ - 1) * b = (2 * κ - 1) * a + (2 * κ - 1) * P.d := by
    have hmul := congrArg (fun x => (2 * κ - 1) * x) hbe
    have hdist : (2 * κ - 1) * (a + P.d) =
        (2 * κ - 1) * a + (2 * κ - 1) * P.d := by ring
    omega
  have hcoef2 : 2 * κ * b = 2 * κ * a + 2 * κ * P.d := by
    have hmul := congrArg (fun x => 2 * κ * x) hbe
    have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
    omega
  have hcoef3 : 2 * κ * P.d = (2 * κ - 1) * P.d + P.d := by
    have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
    conv_lhs => rw [e1]
    ring
  have hκd : 2 * κ * P.d ≤ 2 * P.k * P.d := by
    apply Nat.mul_le_mul_right
    omega
  have hposlt : pos < P.d := by
    have h2 : (2 * κ - 1) * b + b = 2 * κ * b := by
      have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
      conv_rhs => rw [e1]
      ring
    omega
  have heq : pos + (descentL κ i a b P.d * P.d + (2 * κ - 1) * P.d) =
      (i + P.r) + 2 * P.k * P.d := by
    have hCle : 2 * κ * a + (2 * κ - 1) * P.d ≤ wL + b := by
      have h2 : (2 * κ - 1) * b + b = 2 * κ * b := by
        have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
        conv_rhs => rw [e1]
        ring
      omega
    have hle : descentL κ i a b P.d * P.d ≤ 2 * κ * a + i := by
      have hpos : 0 < (2 * κ - 1) * b - P.d := by
        have h1p : P.d ≤ (2 * κ - 1) * P.d := by
          conv_lhs => rw [← Nat.one_mul P.d]
          apply Nat.mul_le_mul_right
          omega
        have h2p : (2 * κ - 1) * P.d ≤ (2 * κ - 1) * b := by
          apply Nat.mul_le_mul_left
          have hb2 : b = a + P.d := P.hb_eq
          omega
        have hb3 : P.d < (2 * κ - 1) * b := by
          have hlt1 : (2 * κ - 1) * P.d < (2 * κ - 1) * b := by
            apply (Nat.mul_lt_mul_left (by omega : 0 < 2 * κ - 1)).mpr
            omega
          omega
        omega
      have hw1' : (2 * κ - 1) * b - P.d ≤ wL := hw1
      by_contra hcon
      push_neg at hcon
      rw [hwL_def] at hw1'
      omega
    have hmask : wL + descentL κ i a b P.d * P.d = 2 * κ * a + i := by
      rw [hwL_def]
      exact Nat.sub_add_cancel hle
    have hmask2 : wL + descentL κ i a b P.d * P.d = 2 * κ * a + i := hmask
    have hb2k2 : b = 2 * P.k * P.d + P.r := hb2k
    rw [hpos_def]
    omega
  have hmod : pos % P.d = (i + P.r) % P.d := by
    have h := congrArg (fun x => x % P.d) heq
    have e1 : (pos + (descentL κ i a b P.d * P.d + (2 * κ - 1) * P.d)) % P.d
        = pos % P.d := by
      rw [show descentL κ i a b P.d * P.d + (2 * κ - 1) * P.d
          = (descentL κ i a b P.d + (2 * κ - 1)) * P.d by ring,
        Nat.add_mul_mod_self_right]
    have e2 : ((i + P.r) + 2 * P.k * P.d) % P.d = (i + P.r) % P.d := by
      rw [show 2 * P.k * P.d = (2 * P.k) * P.d by ring,
        Nat.add_mul_mod_self_right]
    omega
  have hposeq : pos = (i + P.r) % P.d := by
    rw [← hmod, Nat.mod_eq_of_lt hposlt]
  omega

theorem bkDescent_chain {a b : ℕ} (P : Conj3Params a b) {κ i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hi : i < P.d) :
    (bkDescent κ i a b P.d).IsChain (valRel2 a b) := by
  have hdpos : 0 < P.d := P.hdpos
  have hC : (2 * κ - 1) * b ≤ 2 * κ * a + i := by
    have h := P.h2κa_ge hκ hκ1
    omega
  obtain ⟨-, hge, -⟩ := descentL_bounds hdpos (by
    have hbpos : 0 < b := by
      have hbe : b = a + P.d := P.hb_eq
      omega
    exact Nat.mul_pos (by omega) hbpos) hC
  have hbT : b ≤ (2 * κ - 1) * b := by
    conv_lhs => rw [← Nat.one_mul b]
    apply Nat.mul_le_mul_right
    omega
  unfold bkDescent
  exact descentStep_chain hbT P.hb_eq hge

theorem bkDescent_nodup {a b : ℕ} (P : Conj3Params a b) {κ i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hi : i < P.d) :
    (bkDescent κ i a b P.d).Nodup := by
  have hdpos : 0 < P.d := P.hdpos
  have ha1 : 1 ≤ a := by
    have h := P.ha_ge hκ hκ1
    have h1 : (2 * κ - 1) * P.d ≥ 1 := by
      have h2 : 1 ≤ 2 * κ - 1 := by omega
      have h3 : 1 ≤ P.d := P.hdpos
      nlinarith [h2, h3]
    omega
  have hbpos : 0 < b := by
    have h := P.hb_eq
    omega
  have hC : (2 * κ - 1) * b ≤ 2 * κ * a + i := by
    have h := P.h2κa_ge hκ hκ1
    omega
  obtain ⟨⟨hw1, hw2⟩, hge, hge2⟩ := descentL_bounds hdpos (by
    have hbpos : 0 < b := by
      have hbe : b = a + P.d := P.hb_eq
      omega
    exact Nat.mul_pos (by omega) hbpos) hC
  have hbe : b = a + P.d := P.hb_eq
  have hcoef2 : 2 * κ * b = 2 * κ * a + 2 * κ * P.d := by
    have hmul := congrArg (fun x => 2 * κ * x) hbe
    have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
    omega
  have hcoef3 : 2 * κ * P.d = (2 * κ - 1) * P.d + P.d := by
    have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
    conv_lhs => rw [e1]
    ring
  have hmid : (2 * κ - 1) * a ≤ (2 * κ - 1) * b - P.d := by
    have h1 : (2 * κ - 1) * b = (2 * κ - 1) * a + (2 * κ - 1) * P.d := by
      have hmul := congrArg (fun x => (2 * κ - 1) * x) hbe
      have hdist : (2 * κ - 1) * (a + P.d) =
          (2 * κ - 1) * a + (2 * κ - 1) * P.d := by ring
      omega
    have h2 : (2 * κ - 1) * P.d = P.d + ((2 * κ - 1) * P.d - P.d) := by
      have h3 : (2 * κ - 1) * P.d ≥ P.d := by
        conv_rhs => rw [← Nat.one_mul P.d]
        exact Nat.mul_le_mul_right P.d (by omega)
      omega
    omega
  have hκd : 2 * κ * P.d ≤ 2 * P.k * P.d := by
    apply Nat.mul_le_mul_right
    omega
  have hfin_gt_u : 2 * κ * a + i < 2 * κ * b - P.d := by
    have h2 : (2 * κ - 1) * b + b = 2 * κ * b := by
      have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
      conv_rhs => rw [e1]
      ring
    have e2 : 2 * κ * b - P.d = 2 * κ * a + (2 * κ - 1) * P.d := by omega
    rw [e2]
    have hκ' : 1 ≤ κ := hκ1
    have e3 : (2 * κ - 1) * P.d ≥ P.d := by
      conv_rhs => rw [← Nat.one_mul P.d]
      exact Nat.mul_le_mul_right P.d (by omega)
    omega
  unfold bkDescent
  refine descentStep_nodup_aux hκ1 P.hb_eq hdpos hbpos ha1 hge2 hge ?_ ?_
    hfin_gt_u ?_ hmid
  · omega
  · have h2 : (2 * κ - 1) * b + b = 2 * κ * b := by
      have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
      conv_rhs => rw [e1]
      ring
    have e2 : 2 * κ * b - P.d = 2 * κ * a + (2 * κ - 1) * P.d := by omega
    rw [e2]
    have hκ' : 1 ≤ κ := hκ1
    have e3 : (2 * κ - 1) * P.d ≥ P.d := by
      conv_rhs => rw [← Nat.one_mul P.d]
      exact Nat.mul_le_mul_right P.d (by omega)
    omega
  · intro j _
    have h1 : (2 * κ * a + i) - j * P.d ≤ 2 * κ * a + i := Nat.sub_le _ _
    have h3 : 2 * κ * a = (2 * κ - 1) * a + a := by
      have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
      conv_lhs => rw [e1]
      ring
    have h2 : 2 * κ * a + i - b < (2 * κ - 1) * a := by
      have hbe : b = a + P.d := P.hb_eq
      have hC' : (2 * κ - 1) * b ≤ 2 * κ * a + i := hC
      have hcb : (2 * κ - 1) * b = (2 * κ - 1) * a + (2 * κ - 1) * P.d := by
        have hmul := congrArg (fun x => (2 * κ - 1) * x) hbe
        have hdist : (2 * κ - 1) * (a + P.d) =
            (2 * κ - 1) * a + (2 * κ - 1) * P.d := by ring
        omega
      have hca : 2 * κ * a = (2 * κ - 1) * a + a := by
        have e1 : 2 * κ * a = ((2 * κ - 1) + 1) * a :=
          congrArg (fun x => x * a) (by omega : 2 * κ = (2 * κ - 1) + 1)
        rw [e1, Nat.add_mul, Nat.one_mul]
      have hC2 : (2 * κ - 1) * b ≤ 2 * κ * a + i := hC
      have hgeP : P.d ≤ (2 * κ - 1) * P.d := by
        conv_lhs => rw [← Nat.one_mul P.d]
        apply Nat.mul_le_mul_right
        omega
      have hc3 : 2 * κ * P.d = (2 * κ - 1) * P.d + P.d := by
        have e1 : 2 * κ * P.d = ((2 * κ - 1) + 1) * P.d :=
          congrArg (fun x => x * P.d) (by omega : 2 * κ = (2 * κ - 1) + 1)
        rw [e1, Nat.add_mul, Nat.one_mul]
      have hle1 : 2 * κ * a + i - b < (2 * κ - 1) * a := by
        have hi2 : i < P.d := hi
        have hb2 : b = a + P.d := hbe
        have hgeP2 : P.d ≤ (2 * κ - 1) * P.d := hgeP
        have hC3 : (2 * κ - 1) * b ≤ 2 * κ * a + i := hC
        have hcb2 : (2 * κ - 1) * b = (2 * κ - 1) * a + (2 * κ - 1) * P.d := hcb
        have hca2 : 2 * κ * a = (2 * κ - 1) * a + a := hca
        have hc3b : 2 * κ * P.d = (2 * κ - 1) * P.d + P.d := hc3
        have h2kP : 2 * κ * P.d = (2 * κ - 1) * P.d + P.d := hc3b
        have hge1 : (2 * κ - 1) * b - P.d ≤ 2 * κ * a + i := by
          have htmp : (2 * κ * a + i) - descentL κ i a b P.d * P.d ≤ 2 * κ * a + i :=
            Nat.sub_le _ _
          have htmp2 : (2 * κ * a + i) - descentL κ i a b P.d * P.d +
              descentL κ i a b P.d * P.d = 2 * κ * a + i :=
            Nat.sub_add_cancel (by
              have h1 : (2 * κ * a + i) - descentL κ i a b P.d * P.d < (2 * κ - 1) * b := hw2
              have hC2 : (2 * κ - 1) * b ≤ 2 * κ * a + i := hC
              have hge1 : (2 * κ - 1) * b - P.d ≤ (2 * κ * a + i) - descentL κ i a b P.d * P.d := hw1
              have hpos : 0 < (2 * κ - 1) * b - P.d := by
                have h1p : P.d ≤ (2 * κ - 1) * P.d := by
                  conv_lhs => rw [← Nat.one_mul P.d]
                  apply Nat.mul_le_mul_right
                  omega
                have h2p : (2 * κ - 1) * P.d ≤ (2 * κ - 1) * b := by
                  apply Nat.mul_le_mul_left
                  have hb2 : b = a + P.d := P.hb_eq
                  omega
                have hb3 : P.d < (2 * κ - 1) * b := by
                  have hlt1 : (2 * κ - 1) * P.d < (2 * κ - 1) * b := by
                    apply (Nat.mul_lt_mul_left (by omega : 0 < 2 * κ - 1)).mpr
                    omega
                  omega
                omega
              omega)
          omega
        have hpos2 : 0 < (2 * κ - 1) * b - P.d := by
          have h1p : P.d ≤ (2 * κ - 1) * P.d := by
            conv_lhs => rw [← Nat.one_mul P.d]
            apply Nat.mul_le_mul_right
            omega
          have h2p : (2 * κ - 1) * P.d ≤ (2 * κ - 1) * b := by
            apply Nat.mul_le_mul_left
            have hb2 : b = a + P.d := P.hb_eq
            omega
          have hb3 : P.d < (2 * κ - 1) * b := by
            have hlt1 : (2 * κ - 1) * P.d < (2 * κ - 1) * b := by
              apply (Nat.mul_lt_mul_left (by omega : 0 < 2 * κ - 1)).mpr
              omega
            have h1p2 : P.d ≤ (2 * κ - 1) * P.d := by
              conv_lhs => rw [← Nat.one_mul P.d]
              apply Nat.mul_le_mul_right
              omega
            omega
          omega
        have hage : (2 * κ - 1) * P.d ≤ a := P.ha_ge hκ hκ1
        have h798 : 2 * κ * a + i < (2 * κ - 1) * a + b := by omega
        have hgpos : 0 < (2 * κ - 1) * a := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    have hsub2 : (2 * κ * a + i) - j * P.d - b ≤ 2 * κ * a + i - b :=
      Nat.sub_le_sub_right h1 b
    omega

theorem bkDescent_mem_lt {a b : ℕ} (P : Conj3Params a b) {κ i x : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hi : i < P.d)
    (hx : x ∈ bkDescent κ i a b P.d) : x < 2 * κ * b := by
  have hdpos : 0 < P.d := P.hdpos
  have hC : (2 * κ - 1) * b ≤ 2 * κ * a + i := by
    have h := P.h2κa_ge hκ hκ1
    omega
  obtain ⟨⟨hw1, hw2⟩, hge, hge2⟩ := descentL_bounds hdpos (by
    have hbpos : 0 < b := by
      have hbe : b = a + P.d := P.hb_eq
      omega
    exact Nat.mul_pos (by omega) hbpos) hC
  have hbe : b = a + P.d := P.hb_eq
  have hcoef2 : 2 * κ * b = 2 * κ * a + 2 * κ * P.d := by
    have hmul := congrArg (fun x => 2 * κ * x) hbe
    have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
    omega
  have hcoef3 : 2 * κ * P.d = (2 * κ - 1) * P.d + P.d := by
    have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
    conv_lhs => rw [e1]
    ring
  unfold bkDescent at hx
  rcases descentStep_mem hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl
  · have h1 : (2 * κ * a + i) - t * P.d ≤ 2 * κ * a + i := Nat.sub_le _ _
    have h2 : P.d ≤ 2 * κ * P.d := by
      conv_lhs => rw [← Nat.one_mul P.d]
      exact Nat.mul_le_mul_right P.d (by omega)
    have hbound : 2 * κ * a + i < 2 * κ * b := by omega
    omega
  · have h1 : (2 * κ * a + i) - t * P.d - b ≤ 2 * κ * a + i := by
      have h2 : (2 * κ * a + i) - t * P.d - b ≤ (2 * κ * a + i) - t * P.d :=
        Nat.sub_le _ _
      have h3 : (2 * κ * a + i) - t * P.d ≤ 2 * κ * a + i := Nat.sub_le _ _
      omega
    have h3 : P.d ≤ 2 * κ * P.d := by
      conv_lhs => rw [← Nat.one_mul P.d]
      exact Nat.mul_le_mul_right P.d (by omega)
    omega
  · have h2 : (2 * κ - 1) * b + b = 2 * κ * b := by
      have e1 : 2 * κ = (2 * κ - 1) + 1 := by omega
      conv_rhs => rw [e1]
      ring
    omega

/-! ## bkLower：j ≤ κ 下半（κ 归纳） -/

def bkLower (a b d : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | κ + 1, j, i =>
    if j ≤ 1 then bkDescent (κ + 1) i a b d
    else
      [2 * (κ + 1) * a + (j - 1) * d + i,
       2 * (κ + 1) * a + (j - 1) * d + i - b] ++
      bkLower a b d κ (j - 1) i ++
      [(bkLower a b d κ (j - 1) i).getLast?.getD 0 + a,
       (bkLower a b d κ (j - 1) i).getLast?.getD 0 + a + b]

theorem bkLower_ne {a b d κ j i : ℕ} (hκ : 1 ≤ κ) :
    bkLower a b d κ j i ≠ [] := by
  cases κ with
  | zero => omega
  | succ κ =>
    by_cases hj : j ≤ 1
    · simp only [bkLower, if_pos hj]
      exact bkDescent_ne
    · simp only [bkLower, if_neg hj]
      simp

theorem bkLower_head {a b d κ j i : ℕ} (hκ : 1 ≤ κ) (hj1 : 1 ≤ j)
    (hjκ : j ≤ κ) :
    (bkLower a b d κ j i).head? = some (2 * κ * a + (j - 1) * d + i) := by
  cases κ with
  | zero => omega
  | succ κ =>
    by_cases hj : j ≤ 1
    · have hj1' : j = 1 := by omega
      subst hj1'
      simp [bkLower, bkDescent_head]
    · simp [bkLower, hj]

theorem bkLower_length {a b d κ j i : ℕ} (hκ : 1 ≤ κ) (hj1 : 1 ≤ j)
    (hjκ : j ≤ κ) :
    (bkLower a b d κ j i).length =
      descentLen (κ - j + 1) i a b d + 4 * (j - 1) := by
  induction κ generalizing j i with
  | zero => omega
  | succ κ ih =>
    by_cases hj : j ≤ 1
    · have hj1' : j = 1 := by omega
      subst hj1'
      simp only [bkLower, if_pos hj]
      rw [bkDescent_length]
      have hcoef : κ + 1 - 1 + 1 = κ + 1 := by omega
      rw [hcoef]
      simp
    · have hj2 : 2 ≤ j := by omega
      have hκ1 : 1 ≤ κ := by omega
      have ih' := ih hκ1 (show 1 ≤ j - 1 by omega) (show j - 1 ≤ κ by omega)
        (i := i)
      simp only [bkLower, if_neg hj, List.length_append, List.length_cons,
        List.length_nil]
      rw [ih']
      have hcoef : κ - (j - 1) + 1 = κ + 1 - j + 1 := by omega
      rw [hcoef]
      omega

theorem bkLower_getLast {a b : ℕ} (P : Conj3Params a b) {κ j i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ κ)
    (hi : i < P.d) :
    (bkLower a b P.d κ j i).getLast? =
      some (2 * κ * a + (2 * κ - j) * P.d + (i + P.r) % P.d) := by
  induction κ generalizing j i with
  | zero => omega
  | succ κ ih =>
    by_cases hj : j ≤ 1
    · have hj1' : j = 1 := by omega
      subst hj1'
      simp only [bkLower, if_pos hj]
      rw [bkDescent_getLast P (by omega) (by omega) hi]
    · have hj2 : 2 ≤ j := by omega
      have hκ1' : 1 ≤ κ := by omega
      have ihlast := ih hκ1' (by omega) (show 1 ≤ j - 1 by omega)
        (show j - 1 ≤ κ by omega) hi
      have hsub : (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 =
          2 * κ * a + (2 * κ - (j - 1)) * P.d + (i + P.r) % P.d := by
        rw [ihlast]; rfl
      have hcoef : (2 * (κ + 1) - j) * P.d =
          (2 * κ - (j - 1)) * P.d + P.d := by
        have e1 : 2 * (κ + 1) - j = (2 * κ - (j - 1)) + 1 := by omega
        conv_lhs => rw [e1]
        ring
      have hcoef2 : 2 * (κ + 1) * a = 2 * κ * a + 2 * a := by ring
      simp only [bkLower, if_neg hj]
      rw [List.getLast?_append_of_ne_nil]
      · simp [hsub]
        rw [hcoef, hcoef2]
        have hb2 : b = a + P.d := P.hb_eq
        have hcoef3 : (2 * (κ + 1) - j) * P.d + (j - 1) * P.d = (2 * κ + 1) * P.d := by
          have e1 : (2 * (κ + 1) - j) + (j - 1) = 2 * κ + 1 := by omega
          calc (2 * (κ + 1) - j) * P.d + (j - 1) * P.d
              = ((2 * (κ + 1) - j) + (j - 1)) * P.d := by ring
            _ = (2 * κ + 1) * P.d := by rw [e1]
        omega
      · simp

theorem bkLower_chain {a b : ℕ} (P : Conj3Params a b) {κ j i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ κ)
    (hi : i < P.d) :
    (bkLower a b P.d κ j i).IsChain (valRel2 a b) := by
  induction κ generalizing j i with
  | zero => omega
  | succ κ ih =>
    by_cases hj : j ≤ 1
    · have hj1' : j = 1 := by omega
      subst hj1'
      simp only [bkLower, if_pos hj]
      exact bkDescent_chain P (by omega) hκ hi
    · have hj2 : 2 ≤ j := by omega
      have hκ1' : 1 ≤ κ := by omega
      have ihchain := ih hκ1' (by omega) (show 1 ≤ j - 1 by omega)
        (show j - 1 ≤ κ by omega) hi
      have ihhead : (bkLower a b P.d κ (j - 1) i).head? =
          some (2 * κ * a + (j - 1 - 1) * P.d + i) :=
        bkLower_head hκ1' (by omega) (by omega)
      have ihlast := bkLower_getLast P hκ1' (by omega) (show 1 ≤ j - 1 by omega)
        (show j - 1 ≤ κ by omega) hi
      set u := 2 * (κ + 1) * a + (j - 1) * P.d + i with hu_def
      set s := (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 with hs_def
      have hbu : b ≤ u := by
        have h1 : (2 * (κ + 1) - 1) * b ≤ 2 * (κ + 1) * a :=
          P.h2κa_ge (by omega) (by omega)
        have h2 : (2 * (κ + 1) - 1) * b ≥ b := by
          have e1 : 2 * (κ + 1) - 1 = 1 + (2 * (κ + 1) - 1 - 1) := by omega
          conv_lhs => rw [e1]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        omega
      have hsubval : s = 2 * κ * a + (2 * κ - (j - 1)) * P.d + (i + P.r) % P.d := by
        rw [hs_def, ihlast]; rfl
      simp only [bkLower, if_neg hj]
      refine chain_append2 (chain_append2 ?_ ihchain ?_) ?_ ?_
      · rw [List.isChain_pair]
        unfold valRel2
        exact Or.inr (Or.inr (Or.inr (by omega)))
      · intro x hx y hy
        have hx' : x = u - b := by
          simp at hx; exact hx.symm
        have hy' : y = 2 * κ * a + (j - 1 - 1) * P.d + i := by
          rw [ihhead] at hy
          simp at hy; exact hy.symm
        rw [hx', hy']
        unfold valRel2
        refine Or.inr (Or.inl ?_)
        have hcoef : (j - 1) * P.d = (j - 1 - 1) * P.d + P.d := by
          have e1 : j - 1 = (j - 1 - 1) + 1 := by omega
          conv_lhs => rw [e1]
          ring
        have hcoef2 : 2 * (κ + 1) * a = 2 * κ * a + 2 * a := by ring
        have hb_eq : b = a + P.d := P.hb_eq
        omega
      · rw [List.isChain_pair]
        unfold valRel2
        exact Or.inr (Or.inr (Or.inl rfl))
      · intro x hx y hy
        have hx' : s = x := by
          have hgl : (bkLower a b P.d κ (j - 1) i).getLast? =
              some (2 * κ * a + (2 * κ - (j - 1)) * P.d + (i + P.r) % P.d) := ihlast
          have hne : bkLower a b P.d κ (j - 1) i ≠ [] := bkLower_ne hκ1'
          rw [List.getLast?_append_of_ne_nil _ hne] at hx
          rw [hgl] at hx
          simp at hx
          rw [← hx, hs_def, hgl]
          rfl
        have hy' : y = s + a := by
          simp only [List.head?_cons, Option.mem_some_iff] at hy
          rw [← hs_def] at hy
          exact hy.symm
        rw [← hx', hy']
        unfold valRel2
        exact Or.inl rfl

theorem bkLower_mem_lt {a b : ℕ} (P : Conj3Params a b) {κ j i x : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ κ)
    (hi : i < P.d) (hx : x ∈ bkLower a b P.d κ j i) :
    x < 2 * κ * b := by
  induction κ generalizing j i x with
  | zero => omega
  | succ κ ih =>
    by_cases hj : j ≤ 1
    · have hj1' : j = 1 := by omega
      subst hj1'
      simp only [bkLower, if_pos hj] at hx
      exact bkDescent_mem_lt P (by omega) (by omega) hi hx
    · have hj2 : 2 ≤ j := by omega
      have hκ1' : 1 ≤ κ := by omega
      have ihlast := bkLower_getLast P hκ1' (by omega) (show 1 ≤ j - 1 by omega)
        (show j - 1 ≤ κ by omega) hi
      set u := 2 * (κ + 1) * a + (j - 1) * P.d + i with hu_def
      set s := (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 with hs_def
      have hsubval : s = 2 * κ * a + (2 * κ - (j - 1)) * P.d + (i + P.r) % P.d := by
        rw [hs_def, ihlast]; rfl
      have hbe : b = a + P.d := P.hb_eq
      have hcoefb : 2 * (κ + 1) * b = 2 * κ * b + 2 * b := by ring
      have hub : u < 2 * (κ + 1) * b := by
        have h1 : (j - 1) * P.d + i < (κ + 1) * P.d := by
          have h2 : (j - 1) * P.d ≤ κ * P.d :=
            Nat.mul_le_mul_right P.d (by omega)
          have h3 : (κ + 1) * P.d = κ * P.d + P.d := by ring
          omega
        have h4 : 2 * (κ + 1) * b = 2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by
          have hmul := congrArg (fun x => 2 * (κ + 1) * x) hbe
          have hdist : 2 * (κ + 1) * (a + P.d) =
              2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by ring
          omega
        have h5 : (κ + 1) * P.d ≤ 2 * (κ + 1) * P.d := by
          have e1 : (κ + 1) * P.d ≤ (2 * (κ + 1)) * P.d :=
            Nat.mul_le_mul_right P.d (by omega)
          have e2 : (2 * (κ + 1)) * P.d = 2 * (κ + 1) * P.d := by ring
          omega
        omega
      simp only [bkLower, if_neg hj, List.mem_append, List.mem_cons,
        List.mem_singleton, List.mem_nil_iff, or_false] at hx
      rcases hx with ((hx1 | hx1) | hxsub) | hx1 | hx1
      · rw [hx1]; exact hub
      · rw [hx1]
        have h1 : u - b ≤ u := Nat.sub_le _ _
        omega
      · have hsub := ih hκ1' (by omega) (show 1 ≤ j - 1 by omega)
          (show j - 1 ≤ κ by omega) hi hxsub
        omega
      · rw [hx1]
        have e9 : (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 =
            2 * κ * a + (2 * κ - (j - 1)) * P.d + (i + P.r) % P.d := by
          rw [ihlast]; rfl
        rw [e9]
        have hpos : (i + P.r) % P.d < P.d := Nat.mod_lt _ P.hdpos
        have h1 : (2 * κ - (j - 1)) * P.d ≤ (2 * κ - 1) * P.d := by
          apply Nat.mul_le_mul_right
          omega
        have h4 : 2 * (κ + 1) * b = 2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by
          have hmul := congrArg (fun x => 2 * (κ + 1) * x) hbe
          have hdist : 2 * (κ + 1) * (a + P.d) =
              2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by ring
          omega
        have hcoef : (2 * κ - 1) * P.d + P.d = 2 * κ * P.d := by
          have e1 : 2 * κ * P.d = ((2 * κ - 1) + 1) * P.d :=
            congrArg (fun x => x * P.d) (by omega : 2 * κ = (2 * κ - 1) + 1)
          rw [e1, Nat.add_mul, Nat.one_mul]
        have hjle : (j - 1) * P.d ≤ κ * P.d := by
          apply Nat.mul_le_mul_right
          omega
        have h4b : 2 * κ * b = 2 * κ * a + 2 * κ * P.d := by
          have hmul := congrArg (fun x => 2 * κ * x) hbe
          have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
          omega
        omega
      · rw [hx1]
        have e9 : (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 =
            2 * κ * a + (2 * κ - (j - 1)) * P.d + (i + P.r) % P.d := by
          rw [ihlast]; rfl
        rw [e9]
        have hpos : (i + P.r) % P.d < P.d := Nat.mod_lt _ P.hdpos
        have h1 : (2 * κ - (j - 1)) * P.d ≤ (2 * κ - 1) * P.d := by
          apply Nat.mul_le_mul_right
          omega
        have h4 : 2 * (κ + 1) * b = 2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by
          have hmul := congrArg (fun x => 2 * (κ + 1) * x) hbe
          have hdist : 2 * (κ + 1) * (a + P.d) =
              2 * (κ + 1) * a + 2 * (κ + 1) * P.d := by ring
          omega
        have hcoef : (2 * κ - 1) * P.d + P.d = 2 * κ * P.d := by
          have e1 : 2 * κ * P.d = ((2 * κ - 1) + 1) * P.d :=
            congrArg (fun x => x * P.d) (by omega : 2 * κ = (2 * κ - 1) + 1)
          rw [e1, Nat.add_mul, Nat.one_mul]
        have h2 : 2 * (κ + 1) * a = 2 * κ * a + 2 * a := by ring
        have hjle : (j - 1) * P.d ≤ κ * P.d := by
          apply Nat.mul_le_mul_right
          omega
        have h4b : 2 * κ * b = 2 * κ * a + 2 * κ * P.d := by
          have hmul := congrArg (fun x => 2 * κ * x) hbe
          have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
          omega
        omega

theorem bkLower_nodup {a b : ℕ} (P : Conj3Params a b) {κ j i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ κ)
    (hi : i < P.d) :
    (bkLower a b P.d κ j i).Nodup := by
  induction κ generalizing j i with
  | zero => omega
  | succ κ ih =>
    by_cases hj : j ≤ 1
    · have hj1' : j = 1 := by omega
      subst hj1'
      simp only [bkLower, if_pos hj]
      exact bkDescent_nodup P (by omega) (by omega) hi
    · have hj2 : 2 ≤ j := by omega
      have hκ1' : 1 ≤ κ := by omega
      have ihlast := bkLower_getLast P hκ1' (by omega) (show 1 ≤ j - 1 by omega)
        (show j - 1 ≤ κ by omega) hi
      set u := 2 * (κ + 1) * a + (j - 1) * P.d + i with hu_def
      set s := (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 with hs_def
      have hsubval : s = 2 * κ * a + (2 * κ - (j - 1)) * P.d + (i + P.r) % P.d := by
        rw [hs_def, ihlast]; rfl
      have hdpos : 0 < P.d := P.hdpos
      have hbpos : 0 < b := by
        have h := P.hb_eq
        omega
      have hbu : b ≤ u := by
        have h1 : (2 * (κ + 1) - 1) * b ≤ 2 * (κ + 1) * a :=
          P.h2κa_ge (by omega) (by omega)
        have h2 : b ≤ (2 * (κ + 1) - 1) * b := by
          conv_lhs => rw [← Nat.one_mul b]
          exact Nat.mul_le_mul_right b (by omega)
        omega
      have hge : 2 * κ * b ≤ (2 * κ + 1) * a := by
        have hbe : b = a + P.d := P.hb_eq
        have hmul := congrArg (fun x => 2 * κ * x) hbe
        have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
        have h3 : 2 * κ * P.d ≤ a := by
          have h4 := P.ha_ge (κ := κ + 1) (by omega) (by omega)
          have h5 : 2 * κ * P.d ≤ (2 * (κ + 1) - 1) * P.d := by
            apply Nat.mul_le_mul_right
            omega
          omega
        have h2kb : 2 * κ * b = 2 * κ * a + 2 * κ * P.d := by
          have hmul := congrArg (fun x => 2 * κ * x) hbe
          have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
          omega
        have hmul2 : 2 * κ * b = 2 * κ * (a + P.d) := congrArg (fun x => 2 * κ * x) hbe
        have hdist2 : (2 * κ) * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
        have hca2 : 2 * κ * a = (2 * κ - 1) * a + a := by
          have e1 : 2 * κ * a = ((2 * κ - 1) + 1) * a :=
            congrArg (fun x => x * a) (by omega : 2 * κ = (2 * κ - 1) + 1)
          rw [e1, Nat.add_mul, Nat.one_mul]
        have hc2p1 : (2 * κ + 1) * a = 2 * κ * a + a := by ring
        have h2kPd_a : 2 * κ * P.d ≤ a := h3
        omega
      have hub_ge : 2 * κ * b ≤ u - b := by
        have hcoef : P.d ≤ (j - 1) * P.d := by
          conv_lhs => rw [← Nat.one_mul P.d]
          exact Nat.mul_le_mul_right P.d (by omega)
        have hbe : b = a + P.d := P.hb_eq
        have h2 : u - b = (2 * κ + 1) * a + ((j - 1) * P.d + i - P.d) := by
          have h3 : 2 * (κ + 1) * a = (2 * κ + 1) * a + a := by ring
          omega
        omega
      have htail_ge : 2 * κ * b ≤ s + a := by
        rw [hsubval]
        have hpos : 0 ≤ (i + P.r) % P.d := Nat.zero_le _
        have h1 : κ * P.d ≤ (2 * κ - (j - 1)) * P.d :=
          Nat.mul_le_mul_right P.d (by omega)
        have hbe : b = a + P.d := P.hb_eq
        have hmul := congrArg (fun x => 2 * κ * x) hbe
        have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
        have h5 : κ * P.d ≤ a := by
          have h6 := P.ha_ge (κ := κ + 1) (by omega) (by omega)
          have h7 : κ * P.d ≤ (2 * (κ + 1) - 1) * P.d := by
            apply Nat.mul_le_mul_right
            omega
          omega
        have h2kb : 2 * κ * b = 2 * κ * a + 2 * κ * P.d := by
          have hmul := congrArg (fun x => 2 * κ * x) hbe
          have hdist : 2 * κ * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
          omega
        have hmul2 : 2 * κ * b = 2 * κ * (a + P.d) := congrArg (fun x => 2 * κ * x) hbe
        have hdist2 : (2 * κ) * (a + P.d) = 2 * κ * a + 2 * κ * P.d := by ring
        have hca2 : 2 * κ * a = (2 * κ - 1) * a + a := by
          have e1 : 2 * κ * a = ((2 * κ - 1) + 1) * a :=
            congrArg (fun x => x * a) (by omega : 2 * κ = (2 * κ - 1) + 1)
          rw [e1, Nat.add_mul, Nat.one_mul]
        have hc2p1 : (2 * κ + 1) * a = 2 * κ * a + a := by ring
        omega
      have hihlt : ∀ x ∈ bkLower a b P.d κ (j - 1) i, x < 2 * κ * b :=
        fun x hx => bkLower_mem_lt P hκ1' (by omega) (by omega) (by omega) hi hx
      have hihnodup : (bkLower a b P.d κ (j - 1) i).Nodup :=
        ih hκ1' (by omega) (by omega) (by omega) hi
      have hub_lt_tail : s + a < u ∧ u < s + a + b := by
        have h6 : (2 * κ + 1) * P.d ≤ a := by
          have h6b := P.ha_ge (κ := κ + 1) (by omega) (by omega)
          have e1 : 2 * (κ + 1) - 1 = 2 * κ + 1 := by omega
          rw [e1] at h6b
          exact h6b
        have hb_eq2 : b = a + P.d := P.hb_eq
        have hpos2 : (i + P.r) % P.d < P.d := Nat.mod_lt _ hdpos
        have hjle2 : (j - 1) * P.d ≤ κ * P.d := by
          apply Nat.mul_le_mul_right
          omega
        have hcoef122 : (2 * κ - (j - 1)) * P.d + P.d + (j - 1) * P.d =
            (2 * κ + 1) * P.d := by
          have e1 : 2 * κ + 1 = (2 * κ - (j - 1)) + 1 + (j - 1) := by
            have hle : j - 1 ≤ 2 * κ := by omega
            have hn : (2 * κ - (j - 1)) + (j - 1) = 2 * κ := Nat.sub_add_cancel hle
            have hn2 : (2 * κ - (j - 1)) + 1 + (j - 1) = 2 * κ + 1 := by
              have htmp : (2 * κ - (j - 1)) + 1 + (j - 1) =
                  ((2 * κ - (j - 1)) + (j - 1)) + 1 := by
                rw [Nat.add_right_comm]
              rw [htmp, hn]
            omega
          rw [e1]
          ring
        have hu3 : u = 2 * (κ + 1) * a + (j - 1) * P.d + i := hu_def
        have hca3 : 2 * (κ + 1) * a = 2 * κ * a + 2 * a := by ring
        have hgle : (2 * κ - (j - 1)) * P.d ≤ (2 * κ - 1) * P.d := by
          apply Nat.mul_le_mul_right
          omega
        have hge_a : (2 * κ - 1) * P.d ≤ a := P.ha_ge (by omega) (by omega)
        have hcoef122b : (2 * κ + 1) * P.d = (2 * κ) * P.d + P.d := by ring
        have h2k1a : (2 * κ + 1) * a = 2 * κ * a + a := by ring
        have hcoef4b : (2 * κ - 1) * P.d + P.d = (2 * κ) * P.d := by
          have e1 : (2 * κ) * P.d = ((2 * κ - 1) + 1) * P.d := by
            have e2 : 2 * κ = (2 * κ - 1) + 1 := by omega
            conv_lhs => rw [e2]
          rw [e1, Nat.add_mul, Nat.one_mul]
        rw [hsubval, hu3]
        refine ⟨by omega, by
          have hdiff : (2 * κ - (j - 1)) * P.d + P.d + (j - 1) * P.d = (2 * κ + 1) * P.d := hcoef122
          have hdiff2 : (2 * κ + 1) * P.d = (2 * κ) * P.d + P.d := hcoef122b
          have hdiff3 : κ * P.d ≤ (2 * κ) * P.d := by
            apply Nat.mul_le_mul_right
            omega
          have h2n : (2 * κ) * P.d = 2 * (κ * P.d) := by ring
          omega⟩
      have hubsub_lt_tail : u - b < s + a := by
        rw [hsubval]
        have hpos : (i + P.r) % P.d < P.d := Nat.mod_lt _ hdpos
        have h1 : κ * P.d ≤ (2 * κ - (j - 1)) * P.d :=
          Nat.mul_le_mul_right P.d (by omega)
        have h2 : (j - 1) * P.d ≤ κ * P.d :=
          Nat.mul_le_mul_right P.d (by omega)
        have hb_eq : b = a + P.d := P.hb_eq
        omega
      simp only [bkLower, if_neg hj]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨?_, hihnodup, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, List.nodup_singleton _⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact fun hcon => absurd hcon (ne_of_lt (show u < u - b by omega))
        · intro x hx y hy hxy
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with hx1 | hx1
          · rw [hx1] at hxy
            have hlt := hihlt y hy
            omega
          · rw [hx1] at hxy
            have hlt := hihlt y hy
            omega
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_singleton _⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact fun hcon => absurd hcon (ne_of_lt (show s + a < s + a + b by omega))
      · intro x hx y hy hxy
        have hxsub_or : x = u ∨ x = u - b ∨ x ∈ bkLower a b P.d κ (j - 1) i := by
          have h1 : x ∈ ([u, u - b] : List ℕ) ++ bkLower a b P.d κ (j - 1) i := hx
          rw [List.mem_append] at h1
          rcases h1 with h1 | h1
          · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff,
              or_false] at h1
            rcases h1 with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
        have hysub_or : y = u ∨ y = u - b ∨ y ∈ bkLower a b P.d κ (j - 1) i ∨
            y = s + a ∨ y = s + a + b := by
          have hy2 : y ∈ ([u, u - b] : List ℕ) ++ (bkLower a b P.d κ (j - 1) i ++
              [(bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a,
               (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a + b]) := by
            have hmem1 : y ∈ [(bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a,
                (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a + b] := hy
            rw [List.mem_append]
            exact Or.inr (List.mem_append_right _ hmem1)
          rw [List.mem_append] at hy2
          rcases hy2 with hy2 | hy2
          · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff,
              or_false] at hy2
            rcases hy2 with hy2 | hy2
            · exact Or.inl hy2
            · exact Or.inr (Or.inl hy2)
          · rw [List.mem_append] at hy2
            rcases hy2 with hy2 | hy2
            · exact Or.inr (Or.inr (Or.inl hy2))
            · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff,
                or_false] at hy2
              rcases hy2 with hy2 | hy2
              · exact Or.inr (Or.inr (Or.inr (Or.inl hy2)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr hy2)))
        have hge1 : 2 * κ * b ≤ u - b := hub_ge
        have hge2 : 2 * κ * b ≤ s + a := htail_ge
        have hlt1 : s + a < u := hub_lt_tail.1
        have hlt1b : u < s + a + b := hub_lt_tail.2
        have hlt2 : u - b < s + a := hubsub_lt_tail
        have hlt3 : ∀ v ∈ bkLower a b P.d κ (j - 1) i, v < 2 * κ * b := hihlt
        have hltub : u - b < s + a := hubsub_lt_tail
        have hltub2 : s + a < u := hub_lt_tail.1
        rcases hxsub_or with hx1 | hx1 | hxsub
        · rcases hysub_or with hy1 | hy1 | hysub | hy1 | hy1
          · rw [hx1, hy1] at hxy
            have hge_u : 2 * κ * b ≤ u - b := hub_ge
            have hlt_x : ∀ v ∈ bkLower a b P.d κ (j - 1) i, v < 2 * κ * b := hihlt
            have hymem : u ∈ bkLower a b P.d κ (j - 1) i ++
                [(bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a,
                 (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a + b] := by
              have htmp : u = y := hy1.symm
              rw [htmp]
              exact List.mem_append_right _ hy
            rw [List.mem_append] at hymem
            rcases hymem with hymem | hymem
            · have hlt2 := hlt_x _ hymem
              omega
            · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hymem
              rcases hymem with hymem | hymem
              · have h1 : u = s + a := hymem
                have hlt2 : s + a < u := hub_lt_tail.1
                omega
              · have h1 : u = s + a + b := hymem
                have hlt2 : u < s + a + b := hub_lt_tail.2
                omega
          · rw [hx1, hy1] at hxy
            have h1 : u - b < u := by
              have hb0 : 0 < b := hbpos
              omega
            omega
          · have hlt := hihlt y hysub; rw [hx1] at hxy
            have hge : 2 * κ * b ≤ u - b := hub_ge
            omega
          · rw [hx1, hy1] at hxy
            omega
          · rw [hx1, hy1] at hxy; omega
        · rcases hysub_or with hy1 | hy1 | hysub | hy1 | hy1
          · rw [hx1, hy1] at hxy
            have h1 : u - b < u := by omega
            omega
          · rw [hx1, hy1] at hxy
            have hge_u : 2 * κ * b ≤ u - b := hub_ge
            have hlt_x : ∀ v ∈ bkLower a b P.d κ (j - 1) i, v < 2 * κ * b := hihlt
            have hymem : u - b ∈ bkLower a b P.d κ (j - 1) i ++
                [(bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a,
                 (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a + b] := by
              rw [← hy1]
              exact List.mem_append_right _ hy
            rw [List.mem_append] at hymem
            rcases hymem with hymem | hymem
            · have hlt2 := hlt_x _ hymem
              omega
            · simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hymem
              rcases hymem with hymem | hymem
              · have h1 : u - b = s + a := hymem
                omega
              · have h1 : u - b = s + a + b := hymem
                omega
          · have hlt := hihlt y hysub; rw [hx1] at hxy
            have hge : 2 * κ * b ≤ u - b := hub_ge
            omega
          · rw [hx1, hy1] at hxy; omega
          · rw [hx1, hy1] at hxy; omega
        · rcases hysub_or with hy1 | hy1 | hysub | hy1 | hy1
          · have hlt := hihlt x hxsub; rw [hy1] at hxy; omega
          · have hlt := hihlt x hxsub; rw [hy1] at hxy; omega
          · have hlt := hihlt x hxsub
            have hymem : y ∈ [(bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a,
                (bkLower a b P.d κ (j - 1) i).getLast?.getD 0 + a + b] := hy
            simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hymem
            rcases hymem with hy1 | hy1 <;> omega
          · have hlt := hihlt x hxsub; rw [hy1] at hxy; omega
          · have hlt := hihlt x hxsub; rw [hy1] at hxy; omega

/-! ## bkPath（全 j；上半为下半 reverse） -/

def bkPath (a b d r κ j i : ℕ) : List ℕ :=
  if j ≤ κ then bkLower a b d κ j i
  else (bkLower a b d κ (2 * κ + 1 - j) ((i + d - r) % d)).reverse

theorem bkPath_of_le {a b d r κ j i : ℕ} (h : j ≤ κ) :
    bkPath a b d r κ j i = bkLower a b d κ j i := by
  unfold bkPath; rw [if_pos h]

theorem bkPath_of_gt {a b d r κ j i : ℕ} (h : κ < j) :
    bkPath a b d r κ j i =
      (bkLower a b d κ (2 * κ + 1 - j) ((i + d - r) % d)).reverse := by
  unfold bkPath; rw [if_neg (by omega)]

theorem mod_shift_inv {i r d : ℕ} (hi : i < d) (hr : r < d) :
    (((i + d - r) % d) + r) % d = i := by
  by_cases h : r ≤ i
  · have h1 : (i + d - r) % d = i - r := by
      have h5 : i + d - r = (i - r) + d := by omega
      have hlt : i - r < d := by omega
      rw [h5, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [h1]
    have h2 : i - r + r = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]
  · have h1 : (i + d - r) % d = i + d - r := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i + d - r + r = i + d := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem bkPath_head_last {a b : ℕ} (P : Conj3Params a b) {κ j i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ 2 * κ)
    (hi : i < P.d) :
    (bkPath a b P.d P.r κ j i).head? = some (2 * κ * a + (j - 1) * P.d + i) ∧
    ((j ≤ κ →
      (bkPath a b P.d P.r κ j i).getLast? =
        some (2 * κ * a + (2 * κ - j) * P.d + (i + P.r) % P.d)) ∧
     (κ < j →
      (bkPath a b P.d P.r κ j i).getLast? =
        some (2 * κ * a + (2 * κ - j) * P.d + (i + P.d - P.r) % P.d))) := by
  by_cases hj : j ≤ κ
  · rw [bkPath_of_le hj]
    exact ⟨bkLower_head hκ1 hj1 hj,
      fun _ => bkLower_getLast P hκ1 hκ hj1 hj hi,
      fun hlt => absurd hlt (by omega)⟩
  · have hjgt : κ < j := by omega
    have hj'1 : 1 ≤ 2 * κ + 1 - j := by omega
    have hj'κ : 2 * κ + 1 - j ≤ κ := by omega
    have hi' : (i + P.d - P.r) % P.d < P.d := Nat.mod_lt _ P.hdpos
    rw [bkPath_of_gt hjgt]
    constructor
    · rw [List.head?_reverse, bkLower_getLast P hκ1 hκ hj'1 hj'κ hi']
      congr 1
      have hcoef : (2 * κ - (2 * κ + 1 - j)) * P.d = (j - 1) * P.d := by
        have e1 : 2 * κ - (2 * κ + 1 - j) = j - 1 := by omega
        rw [e1]
      rw [hcoef, mod_shift_inv hi P.hr]
    · refine ⟨fun hle => absurd hle (by omega), fun _ => ?_⟩
      · rw [List.getLast?_reverse, bkLower_head hκ1 hj'1 hj'κ]
        congr 1
        have hcoef : (2 * κ + 1 - j - 1) * P.d = (2 * κ - j) * P.d := by
          have e1 : 2 * κ + 1 - j - 1 = 2 * κ - j := by omega
          rw [e1]
        rw [hcoef]

theorem bkPath_length {a b : ℕ} (P : Conj3Params a b) {κ j i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ 2 * κ)
    (hi : i < P.d) :
    (bkPath a b P.d P.r κ j i).length =
      if j ≤ κ then descentLen (κ - j + 1) i a b P.d + 4 * (j - 1)
      else descentLen (j - κ) ((i + P.d - P.r) % P.d) a b P.d + 4 * (2 * κ - j) := by
  by_cases hj : j ≤ κ
  · rw [if_pos hj, bkPath_of_le hj]
    exact bkLower_length hκ1 hj1 hj
  · have hjgt : κ < j := by omega
    have hj'1 : 1 ≤ 2 * κ + 1 - j := by omega
    have hj'κ : 2 * κ + 1 - j ≤ κ := by omega
    have hi' : (i + P.d - P.r) % P.d < P.d := Nat.mod_lt _ P.hdpos
    rw [if_neg hj, bkPath_of_gt hjgt, List.length_reverse]
    rw [bkLower_length hκ1 hj'1 hj'κ]
    have hcoef1 : κ - (2 * κ + 1 - j) + 1 = j - κ := by omega
    have hcoef2 : 2 * κ + 1 - j - 1 = 2 * κ - j := by omega
    rw [hcoef1, hcoef2]

theorem bkPath_ne {a b d r κ j i : ℕ} (hκ : 1 ≤ κ) (hjκ : j ≤ 2 * κ) :
    bkPath a b d r κ j i ≠ [] := by
  by_cases hj : j ≤ κ
  · rw [bkPath_of_le hj]; exact bkLower_ne hκ
  · rw [bkPath_of_gt (by omega : κ < j)]
    simp [bkLower_ne hκ]

theorem valRel2_symm {a b x y : ℕ} (h : valRel2 a b x y) :
    valRel2 a b y x := by
  unfold valRel2 at h ⊢
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem bkPath_chain {a b : ℕ} (P : Conj3Params a b) {κ j i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ 2 * κ)
    (hi : i < P.d) :
    (bkPath a b P.d P.r κ j i).IsChain (valRel2 a b) := by
  by_cases hj : j ≤ κ
  · rw [bkPath_of_le hj]
    exact bkLower_chain P hκ1 hκ hj1 hj hi
  · have hj'1 : 1 ≤ 2 * κ + 1 - j := by omega
    have hj'κ : 2 * κ + 1 - j ≤ κ := by omega
    have hi' : (i + P.d - P.r) % P.d < P.d := Nat.mod_lt _ P.hdpos
    rw [bkPath_of_gt (by omega : κ < j)]
    rw [List.isChain_reverse]
    have hchain := bkLower_chain P hκ1 hκ hj'1 hj'κ hi'
    rw [List.isChain_iff_getElem] at hchain ⊢
    intro t ht
    exact valRel2_symm (hchain t ht)

theorem bkPath_mem_lt {a b : ℕ} (P : Conj3Params a b) {κ j i x : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ 2 * κ)
    (hi : i < P.d) (hx : x ∈ bkPath a b P.d P.r κ j i) :
    x < 2 * κ * b := by
  by_cases hj : j ≤ κ
  · rw [bkPath_of_le hj] at hx
    exact bkLower_mem_lt P hκ1 hκ hj1 hj hi hx
  · rw [bkPath_of_gt (by omega : κ < j), List.mem_reverse] at hx
    have hi' : (i + P.d - P.r) % P.d < P.d := Nat.mod_lt _ P.hdpos
    exact bkLower_mem_lt P hκ1 hκ (by omega) (by omega) hi' hx

theorem bkPath_nodup {a b : ℕ} (P : Conj3Params a b) {κ j i : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ P.k) (hj1 : 1 ≤ j) (hjκ : j ≤ 2 * κ)
    (hi : i < P.d) :
    (bkPath a b P.d P.r κ j i).Nodup := by
  by_cases hj : j ≤ κ
  · rw [bkPath_of_le hj]
    exact bkLower_nodup P hκ1 hκ hj1 hj hi
  · rw [bkPath_of_gt (by omega : κ < j)]
    have hj'1 : 1 ≤ 2 * κ + 1 - j := by omega
    have hj'κ : 2 * κ + 1 - j ≤ κ := by omega
    have hi' : (i + P.d - P.r) % P.d < P.d := Nat.mod_lt _ P.hdpos
    rw [List.nodup_reverse]; exact bkLower_nodup P hκ1 hκ hj'1 hj'κ hi'

end Leaper

