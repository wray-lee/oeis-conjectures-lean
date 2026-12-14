import Proofs.NCTD_CardSub
import Proofs.NCTD_CardSupA
import Proofs.NCTD_CardSupB

/-!
# r41 NCTD 计数：同 s 键集等于 `predKeys`（⊆ 见 CardSub，⊇ 按族见 CardSupA/B）
-/

namespace NCTD

open EJC28P12

lemma s_eq_keys (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    ((Finset.range k).filter (fun β => β % (k / Bpart b k) = s)).biUnion
        (layerKeysNC b M R k r) = predKeys b M R k r s := by
  apply Finset.Subset.antisymm (s_keys_sub b M R k r s hb hM hR hk1 hk2 hk3 hr hs)
  unfold predKeys
  refine Finset.union_subset (Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_) ?_) ?_
  · exact mf_sub b M R k r s hb hM hR hk1 hk2 hk3 hr hs
  · exact iso_sub b M R k r s hb hM hR hk1 hk2 hk3 hr hs
  · exact orph_sub b M R k r s hb hM hR hk1 hk2 hk3 hr hs
  · exact full_sub b M R k r s hb hM hR hk1 hk2 hk3 hr hs
  · exact acc_sub b M R k r s hb hM hR hk1 hk2 hk3 hr hs
  · exact nxt_sub b M R k r s hb hM hR hk1 hk2 hk3 hr hs

lemma range_eq_biUnion (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k) :
    ((Finset.range k).biUnion (layerKeysNC b M R k r)) =
      (Finset.range (k / Bpart b k)).biUnion (predKeys b M R k r) := by
  have hK0pos := K0pos_of b k hb hk1 hk2 hk3
  have hkpos := hkpos_of b k hk1
  ext y
  constructor
  · intro hy
    obtain ⟨β, hβk, hyβ⟩ := Finset.mem_biUnion.1 hy
    simp only [Finset.mem_range] at hβk
    apply Finset.mem_biUnion.2
    refine ⟨β % (k / Bpart b k), Finset.mem_range.2 (Nat.mod_lt _ hK0pos), ?_⟩
    rw [← s_eq_keys b M R k r (β % (k / Bpart b k)) hb hM hR hk1 hk2 hk3 hr
      (Nat.mod_lt _ hK0pos)]
    exact Finset.mem_biUnion.2 ⟨β, by simp [Finset.mem_filter, Finset.mem_range, hβk], hyβ⟩
  · intro hy
    obtain ⟨s, hsK, hyβ⟩ := Finset.mem_biUnion.1 hy
    simp only [Finset.mem_range] at hsK
    rw [← s_eq_keys b M R k r s hb hM hR hk1 hk2 hk3 hr hsK] at hyβ
    obtain ⟨β, hβmem, hyβ2⟩ := Finset.mem_biUnion.1 hyβ
    simp only [Finset.mem_filter, Finset.mem_range] at hβmem
    exact Finset.mem_biUnion.2 ⟨β, Finset.mem_range.2 hβmem.1, hyβ2⟩

end NCTD
