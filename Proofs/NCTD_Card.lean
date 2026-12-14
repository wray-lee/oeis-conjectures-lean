import Proofs.NCTD_Top
import Proofs.NCTD_CardSet
import Proofs.NCTD_CardSum

/-!
# r41 NCTD：键计数（proof.md Lemma D 计数部分）

`ncKey_card`：`Nat.card (range ncKeyOf) = M*(K0+2) + eNCTD b k r`。
逐层键集与逐层计数见 `NCTD_Top`（`layerKeysNC`、`layerKeysNC_card`）。
-/

namespace NCTD

open EJC28P12

/-- 数值前缀键：`ncKeyOf b M R k r N := ncKey b M R k r (N%k) (TD.xsOf b M (N/k))`。 -/
def ncKeyOf (b M R k r N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ncKey b M R k r (N % k) (TD.xsOf b M (N / k))

/-- 键基数（proof.md:462-513 Lemma D 计数）：`Nat.card (range ncKeyOf) = M*(K0+2) + eNCTD b k r`。
路线：`range = ⋃ β<k layerKeysNC β`（`ncKey_reachable`），逐 s 合并族 M、
额外族（t-孤儿/全分裂/s*-隔离）各 M（Lemma D），`acc` 分裂 `+1`（通用）、
顶层 `r>t` 时 `acc` 给 `+2`、`nxt` 在 `C_r≠∅` 时给 `+2`（`crossed_predecessor`），
dip 与子句 1 时 `acc/nxt` 恒定给 0。仿 `TD_Coprime.copKey_card`（:1612）+ `layerKeys_card`（:1549）重构。L。 -/
lemma mem_predKeys_fst (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (hy : y ∈ predKeys b M R k r s) : y.1 = s := by
  rw [← s_eq_keys b M R k r s hb hM hR hk1 hk2 hk3 hr hs] at hy
  obtain ⟨β, hβ, hyβ⟩ := Finset.mem_biUnion.1 hy
  rw [Finset.mem_filter] at hβ
  unfold layerKeysNC at hyβ
  rcases Finset.mem_insert.1 hyβ with h | h
  · rw [h, ncKey_fst]
    exact hβ.2
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
    rw [ncKey_fst]
    exact hβ.2

theorem ncKey_card (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k) :
    Nat.card (Set.range (ncKeyOf b M R k r)) =
      M * (k / Bpart b k + 2) + eNCTD b k r := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
  -- range ncKeyOf = ↑(biUnion layerKeysNC)
  have hset : Set.range (ncKeyOf b M R k r) =
      ↑((Finset.range k).biUnion (layerKeysNC b M R k r)) := by
    ext y
    constructor
    · rintro ⟨N, rfl⟩
      apply Finset.mem_biUnion.2
      refine ⟨N % k, Finset.mem_range.2 (Nat.mod_lt _ hkpos), ?_⟩
      show ncKey b M R k r (N % k) (TD.xsOf b M (N / k)) ∈ layerKeysNC b M R k r (N % k)
      unfold layerKeysNC
      by_cases hq0 : N / k = 0
      · rw [hq0, TD.xsOf_zero]
        apply Finset.mem_insert_self
      · have hxs : TD.xsOf b M (N / k) =
            (1, if (N / k) % b = b - 1 then 1 else 0, TD.occTD b (N / k) % M) := by
          simp [TD.xsOf, hq0]
        rw [hxs]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.2
        refine ⟨⟨if (N / k) % b = b - 1 then 1 else 0, TD.occTD b (N / k) % M⟩, ?_, ?_⟩
        · simp [Finset.mem_range, Nat.mod_lt _ (by omega : 0 < M)]
          by_cases h1 : (N / k) % b = b - 1 <;> simp [h1]
        · rfl
    · intro hy
      obtain ⟨β, hβk, hyβ⟩ := Finset.mem_biUnion.1 hy
      simp only [Finset.mem_range] at hβk
      -- layerKeysNC β 的元素由 reachable 给出
      unfold layerKeysNC at hyβ
      rcases Finset.mem_insert.1 hyβ with h | h
      · rw [h]
        obtain ⟨N, hN⟩ := ncKey_reachable b M R k r β hb hM hR hk1 hk2 hk3 hr hβk
          (0, 0, 0) (Or.inl rfl)
        exact ⟨N, hN⟩
      · obtain ⟨⟨ℓ, μ⟩, hpm, rfl⟩ := Finset.mem_image.1 h
        simp only [Finset.mem_product, Finset.mem_range] at hpm
        obtain ⟨hℓ, hμ⟩ := hpm
        obtain ⟨N, hN⟩ := ncKey_reachable b M R k r β hb hM hR hk1 hk2 hk3 hr hβk
          (1, ℓ, μ) (Or.inr ⟨rfl, hℓ, hμ⟩)
        exact ⟨N, hN⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    range_eq_biUnion b M R k r hb hM hR hk1 hk2 hk3 hr]
  have hdisj : ∀ s ∈ Finset.range (k / Bpart b k), ∀ t ∈ Finset.range (k / Bpart b k),
      s ≠ t → Disjoint (predKeys b M R k r s) (predKeys b M R k r t) := by
    intro s hs t ht hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 : y.1 = s := mem_predKeys_fst b M R k r s hb hM hR hk1 hk2 hk3 hr
      (Finset.mem_range.1 hs) y hy1
    have h2 : y.1 = t := mem_predKeys_fst b M R k r t hb hM hR hk1 hk2 hk3 hr
      (Finset.mem_range.1 ht) y hy2
    exact hne (h1.symm.trans h2)
  rw [Finset.card_biUnion hdisj]
  exact total_eNCTD b M R k r hb hM hR hk1 hk2 hk3 hr

end NCTD
