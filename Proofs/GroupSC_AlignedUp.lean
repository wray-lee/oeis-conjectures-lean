import Proofs.GroupSC_Suffix

/-!
# GroupSC 第二阶段：一般 t 的分类器与上界

对应纸面稿 §2.4 (2.6)。类标签：短类是 (α, λ)，α < z 为使 P N α 成立的最小
α，λ = κ(Φ(Y)) ∈ U / K（Y 是 P N α 给出的商，见 Quot 的 Yq）；
其余前缀取键 (N % k, Φ(N / k) + K)。标签类型基数 z * t + k * c，给出上界；
t = 1 时即第一阶段 Upper 的 z + k * c（此时 |U / K| = 1）。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

open Classical in
/-- 一般 t 的前缀类：使 P 成立的最小 α < z 与 λ = Φ(Y) + K ∈ U / K，
否则取键 (N % k, Φ(N / k) + K)。 -/
noncomputable def clsG (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (N : ℕ) :
    (Fin z × ↥(UK b φ S)) ⊕
      (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))) :=
  if h : ∃ α, α < z ∧ P b φ S k z r N α then
    Sum.inl (⟨Nat.find h, (Nat.find_spec h).1⟩,
      ⟨kappa b φ S hb (Yq b k z r N (Nat.find h)),
        kappa_mem_UK b φ S hb
          (Phi_Yq_mem b φ S k z r N (Nat.find h) hb (Nat.find_spec h).2)⟩)
  else Sum.inr (⟨N % k, Nat.mod_lt _ hk⟩, kappa b φ S hb (N / k))

/-- 同类的两个前缀对任意后缀的接受性相同（一般 t：短类靠 alpha_congr，
长类靠 long_congr）。 -/
lemma inT_eq_of_clsG (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hr : r < k * b ^ z) (N N' : ℕ)
    (hcls : clsG b φ S k z r hb hk N = clsG b φ S k z r hb hk N') (l e : ℕ)
    (he : e < b ^ l) :
    inTG b φ S (k * b ^ z) r (N * b ^ l + e) ↔
      inTG b φ S (k * b ^ z) r (N' * b ^ l + e) := by
  classical
  unfold clsG at hcls
  split_ifs at hcls with h h'
  · have hpair := Sum.inl.inj hcls
    have hfind : Nat.find h = Nat.find h' :=
      congrArg Fin.val (congrArg Prod.fst hpair)
    have hlam : kappa b φ S hb (Yq b k z r N (Nat.find h)) =
        kappa b φ S hb (Yq b k z r N' (Nat.find h')) :=
      congrArg Subtype.val (congrArg Prod.snd hpair)
    have hPα := (Nat.find_spec h).2
    have hPα' := (Nat.find_spec h').2
    rw [← hfind] at hPα' hlam
    have hαz := (Nat.find_spec h).1
    by_cases hl : Nat.find h ≤ l
    · exact alpha_congr b φ S k z r N N' _ l e hb hφ0 hk hr hαz.le hl he hPα hPα'
        ((kappa_eq_iff b φ S hb _ _).1 hlam)
    · push Not at hl
      constructor
      · intro hT
        exact absurd (Nat.find_min' h ⟨by omega, short_P b φ S k z r N l e (by omega) he hT⟩)
          (by omega)
      · intro hT
        exact absurd (Nat.find_min' h' ⟨by omega, short_P b φ S k z r N' l e (by omega) he hT⟩)
          (by omega)
  · have hpair := Sum.inr.inj hcls
    have h1 : N % k = N' % k := congrArg (fun p => (p.1 : ℕ)) hpair
    have h2 : kappa b φ S hb (N / k) = kappa b φ S hb (N' / k) := congrArg Prod.snd hpair
    by_cases hl : z ≤ l
    · exact long_congr b φ S k z r N N' l e hb hφ0 hk hl he h1
        ((kappa_eq_iff b φ S hb _ _).1 h2)
    · push Not at hl
      constructor
      · intro hT; exact absurd ⟨l, hl, short_P b φ S k z r N l e hl.le he hT⟩ h
      · intro hT; exact absurd ⟨l, hl, short_P b φ S k z r N' l e hl.le he hT⟩
          ‹¬∃ α, α < z ∧ P b φ S k z r N' α›

/-- 一般 t 的上界：左商族有限，且基数 ≤ z * t + k * c（纸面稿 (2.6)）。 -/
lemma famG_upper_gen [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hr : r < k * b ^ z) :
    Finite (Set.range (famOf (LG b φ S (k * b ^ z) r))) ∧
      Nat.card (Set.range (famOf (LG b φ S (k * b ^ z) r))) ≤
        z * tCnt b φ S + k * cIdx b φ S := by
  let f : Set.range (famOf (LG b φ S (k * b ^ z) r)) →
      (Fin z × ↥(UK b φ S)) ⊕
        (Fin k × (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ))) :=
    fun T => clsG b φ S k z r hb hk (val b (Classical.choose T.2))
  have hf : Function.Injective f := by
    intro T T' hTT
    apply Subtype.ext
    have hS : famOf (LG b φ S (k * b ^ z) r) (Classical.choose T.2) = T.1 :=
      Classical.choose_spec T.2
    have hS' : famOf (LG b φ S (k * b ^ z) r) (Classical.choose T'.2) = T'.1 :=
      Classical.choose_spec T'.2
    rw [← hS, ← hS']
    ext v
    rw [mem_famOf_LG b φ S k z r hb hk hr, mem_famOf_LG b φ S k z r hb hk hr]
    exact inT_eq_of_clsG b φ S k z r hb hφ0 hk hr _ _ hTT _ _ (val_lt_base_pow_length hb v)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have h := Nat.card_le_card_of_injective f hf
  have hc : cIdx b φ S =
      Nat.card (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) := rfl
  rw [hc, ← card_UK_eq_tCnt b φ S]
  simpa [Nat.card_sum, Nat.card_prod] using h

end GroupSC
