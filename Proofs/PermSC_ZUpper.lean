import Proofs.PermSC_Suffix

/-!
# PermSC M5a：aligned formula 的 z = 0 上界

长标签 `(N % k, beh (run (N / k) c0))` 完全决定左商，故
`sc (LP k r) ≤ k * Nat.card Cmin`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*} [Finite σ]

/-- z = 0 时的长标签。 -/
def label (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (k : ℕ)
    (hk : 0 < k) (N : ℕ) : Fin k × Cmin b δ c0 F :=
  (⟨N % k, Nat.mod_lt _ hk⟩, ⟨beh b δ F (run b δ (N / k) c0), ⟨N / k, rfl⟩⟩)

/-- 同标签的两个前缀有相同左商。 -/
lemma qT_eq_of_label {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (k r N N' : ℕ) (hk : 0 < k)
    (h : label b δ c0 F k hk N = label b δ c0 F k hk N') :
    qT b δ c0 F k r N = qT b δ c0 F k r N' := by
  have hmod : N % k = N' % k := congrArg (fun p => (p.1 : ℕ)) h
  have hbeh : beh b δ F (run b δ (N / k) c0) = beh b δ F (run b δ (N' / k) c0) :=
    congrArg (fun p => (p.2 : Set ℕ)) h
  exact qT_eq_of_beh hb hδ0 c0 F k r N N' hk hmod hbeh

/-- 行为集族有限。 -/
lemma Cmin_finite (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) :
    Finite (Cmin b δ c0 F) := by
  apply (Set.finite_range (fun s : σ => beh b δ F s)).subset
  rintro β ⟨N, rfl⟩
  exact ⟨run b δ N c0, rfl⟩

/-- z = 0 的上界。 -/
lemma sc_LP_coprime_le {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (c0 : σ) (F : Set σ) (k r : ℕ) (hk : 0 < k) (hr : r < k) :
    sc (LP b δ c0 F k r) ≤ k * Nat.card (Cmin b δ c0 F) := by
  classical
  letI := Cmin_finite b δ c0 F
  let f : Set.range (qT b δ c0 F k r) → Fin k × Cmin b δ c0 F := fun T =>
    label b δ c0 F k hk (Classical.choose T.2)
  have hf : Function.Injective f := by
    intro T T' hTT
    apply Subtype.ext
    have hS : qT b δ c0 F k r (Classical.choose T.2) = T.1 := Classical.choose_spec T.2
    have hS' : qT b δ c0 F k r (Classical.choose T'.2) = T'.1 := Classical.choose_spec T'.2
    rw [← hS, ← hS']
    exact qT_eq_of_label hb hδ0 c0 F k r _ _ hk hTT
  have h := Nat.card_le_card_of_injective f hf
  rw [sc_eq_card_qT b δ c0 F k r hb hk hr]
  simpa [Nat.card_prod] using h

end PermSC
