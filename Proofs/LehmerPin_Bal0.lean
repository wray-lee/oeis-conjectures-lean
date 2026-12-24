import Proofs.LehmerPin_Rel

/-!
# States without a pinned pair

If the state `w` satisfies the balance condition and `(w, v)` are related by `pairRel`, then `v`
vanishes at all sequences of zeros after every balanced list of elements whose lowest frequency is
divisible by a fixed number (`qz_of_bal`). This gives a relation between the frequencies `1` and `2`
of the last letter (`QZ.free`).
-/

open Finset Module Filter Topology

namespace LehmerLim

/-- The value at the sequence of `n` zeros. -/
def zv (v : Wv) (n : ℕ) : ℂ := v n fun _ => 0

lemma zv_pow (k : ℕ) (v : Wv) : ∀ i j : ℕ, j + i ≤ k →
    zv ((insW k 0 ^ i : End ℂ Wv) v) j = zv v (j + i)
  | 0, j, _ => by simp
  | i + 1, j, h => by
    have h1 : (Fin.cons (α := fun _ => ℤ) 0 fun _ => 0 : Fin (j + 1) → ℤ) = fun _ => 0 := by
      funext u; refine Fin.cases rfl (fun u => rfl) u
    have h2 : zv ((insW k 0 ^ (i + 1) : End ℂ Wv) v) j = zv ((insW k 0 ^ i : End ℂ Wv) v) (j + 1) := by
      unfold zv
      rw [pow_succ', Module.End.mul_apply, insW_apply, if_pos (by omega), h1]
    rw [h2, zv_pow k v i (j + 1) (by omega), Nat.add_right_comm, Nat.add_assoc]

lemma zv_ex (k : ℕ) (v : Wv) (t : ℂ) :
    zv (ex (insW k 0) t v) 0 = ∑ i ∈ range (k + 1), t ^ i / (i.factorial : ℂ) * zv v i := by
  rw [ex_eq_sum (insW_nilpotent k), LinearMap.sum_apply]
  unfold zv
  rw [Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  have h := zv_pow k v i 0 (by have := mem_range.mp hi; omega)
  rw [zero_add] at h
  unfold zv at h
  rw [LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, h, smul_eq_mul]

/-- The final position enters only through an exponential. -/
lemma wRun_level (k : ℕ) (b : ℝ) : ∀ (l : List (ℤ × ℝ)) (y₀ : ℝ) (v : Wv),
    wRun k b y₀ l v = ex (insW k 0) ((-b : ℝ) : ℂ) (wRun k 0 y₀ l v)
  | [], y₀, v => by
    rw [wRun, wRun, ← Module.End.mul_apply, ← ex_add ⟨_, insW_nilpotent k⟩]
    congr 2; push_cast; ring
  | (ξ, y) :: l, y₀, v => by rw [wRun, wRun, wRun_level k b l]

/-- The state vanishes at zeros after all balanced lists of elements whose lowest frequency is
divisible by `n₀`. -/
def QZ (k n₀ : ℕ) (v : Wv) : Prop :=
  ∀ (E : List (ℤ × ℚ)) (p : ℤ) (z : ℚ), AdmE (E ++ [(p, z)]) → (n₀ : ℤ) ∣ p →
    ((E ++ [(p, z)]).map fun q => (q.1 : ℚ) / q.2).sum = 0 →
    ∀ i ≤ k, zv (stE k v (E ++ [(p, z)])) i = 0

theorem qz_of_bal {m : ℕ} {w v : Wv} (hw : BalZero (m + 2) w) (hR : (w, v) ∈ pairRel) :
    QZ m (m + 2).factorial v := by
  intro E p z hE hp hsum
  have hz : 0 < z ∧ z < 1 := hE.2.2 (p, z) (by simp)
  have hp0 : p ≠ 0 := hE.1 (p, z) (by simp)
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz.1
  have hz1R : (z : ℝ) < 1 := by exact_mod_cast hz.2
  have hEz : ∀ q ∈ E, z < q.2 := fun q hq =>
    (List.pairwise_append.mp hE.2.1).2.2 q hq (p, z) (by simp)
  have key : ∀ t : ℕ, 2 ≤ t → t ≤ m + 2 →
      zv (ex (insW m 0) ((-(z / t : ℝ) : ℝ) : ℂ) (stE m v (E ++ [(p, z)]))) 0 = 0 := by
    intro t ht htm
    have ht0 : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
    have ht0R : (0 : ℝ) < t := by exact_mod_cast ht0
    obtain ⟨f, hf⟩ : (t : ℤ) ∣ p :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (by omega) htm)).trans hp
    have hf0 : f ≠ 0 := by rintro rfl; exact hp0 (by rw [hf, mul_zero])
    have hpf : (p : ℚ) / t = f := by rw [hf]; push_cast; field_simp
    have hy : (0 : ℝ) < z / t := div_pos hzR ht0R
    have h := wRun_zero_of_list hw
      ((E.map fun q => (q.1, q.2 * t / z, false)) ++ [(p, (t : ℚ), true)])
      ?_ ?_ ?_ true ?_ hf0 (neg_ne_zero.mpr hf0) ?_ ?_ hy ?_ ?_
    · have hl : (((E.map fun q => (q.1, q.2 * t / z, false)) ++ [(p, (t : ℚ), true)]).map
          fun q : ℤ × ℚ × Bool => (q.1, (q.2.1 : ℝ) * (z / t))) =
          (E ++ [(p, z)]).map fun q => (q.1, (q.2 : ℝ)) := by
        rw [List.map_append, List.map_append, List.map_map]
        congr 1
        · refine List.map_congr_left fun q _ => ?_
          simp only [Function.comp_apply]
          congr 1; push_cast; field_simp
        · simp only [List.map_cons, List.map_nil]
          congr 2; push_cast; field_simp
      rw [hl] at h
      have h2 := (resp_pair m).wRun (z / t : ℝ) ((E ++ [(p, z)]).map fun q => (q.1, (q.2 : ℝ))) 1
        (fun q hq => by
          obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
          exact hE.1 q' hq') hR
      have h3 := h2 0 (fun _ => 0) f (-f) hf0 (neg_ne_zero.mpr hf0)
      have h4 : (Fin.snoc (α := fun _ => ℤ) (Fin.snoc (α := fun _ => ℤ) (fun _ : Fin 0 => (0 : ℤ)) f)
          (-f) : Fin 2 → ℤ) = ![f, -f] := by
        funext i; fin_cases i <;> rfl
      rw [if_pos (add_neg_cancel f)] at h3
      change (f : ℂ) * wRun (m + 2) (z / t : ℝ) 1 _ w 2 _ = _ at h3
      rw [h4, h, mul_zero] at h3
      unfold stE
      rw [← wRun_level]
      exact h3.symm
    · refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · refine List.pairwise_map.mpr ((List.pairwise_append.mp hE.2.1).1.imp fun {a b} hab => ?_)
        have := hz.1
        simp only
        gcongr
      · intro a ha b hb
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_singleton.mp hb]
        simp only
        rw [lt_div_iff₀ hz.1, mul_comm]
        exact mul_lt_mul_of_pos_right (hEz q hq) ht0
    · intro a ha
      have h2t : (1 : ℚ) < t := by exact_mod_cast (by omega : 1 < t)
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        simp only
        rw [lt_div_iff₀ hz.1]
        have := hEz q hq
        nlinarith
      · rw [List.mem_singleton.mp ha]; exact h2t
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact hE.1 q (List.mem_append_left _ hq)
      · rw [List.mem_singleton.mp ha]; exact hp0
    · intro a ha hab
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact absurd hab (by simp)
      · rw [List.mem_singleton.mp ha]; exact ⟨t, rfl⟩
    · have h5 : (E.map fun q => (q.1 : ℚ) / q.2).sum = -(p / z) := by
        rw [List.map_append, List.sum_append] at hsum
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
        linarith
      rw [List.map_append, List.map_map, List.sum_append]
      have h6 : (E.map ((fun q : ℤ × ℚ × Bool => if q.2.2 then 0 else (q.1 : ℚ) / q.2.1) ∘
          fun q => (q.1, q.2 * t / z, false))).sum = (E.map fun q => (q.1 : ℚ) / q.2).sum * (z / t) := by
        rw [← List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun q hq => ?_
        have hq0 : q.2 ≠ 0 := (hz.1.trans (hEz q hq)).ne'
        have := hz.1.ne'
        simp only [Function.comp_apply, Bool.false_eq_true, if_false]
        field_simp
      rw [h6, h5, ← hpf]
      have := hz.1.ne'
      simp
      field_simp
      ring
    · rw [List.map_append, List.map_map, List.sum_append]
      have h6 : (E.map ((fun q : ℤ × ℚ × Bool => if q.2.2 then (q.1 : ℚ) / q.2.1 else 0) ∘
          fun q => (q.1, q.2 * t / z, false))).sum = 0 := by
        refine List.sum_eq_zero fun a ha => ?_
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
        simp
      rw [h6]
      push_cast
      rw [← hpf]
      simp
    · rw [div_lt_one ht0R]
      have : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
      linarith
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        have h7 : (q.2 : ℝ) < 1 := by exact_mod_cast (hE.2.2 q (List.mem_append_left _ hq)).2
        have h8 : ((q.2 * t / z : ℚ) : ℝ) * (z / t) = q.2 := by push_cast; field_simp
        simp only
        rw [h8]; exact h7
      · rw [List.mem_singleton.mp ha]
        have h8 : (((t : ℕ) : ℚ) : ℝ) * (z / t) = z := by push_cast; field_simp
        simp only
        rw [h8]; exact hz1R
  -- a polynomial with too many roots
  set S := stE m v (E ++ [(p, z)]) with hS
  let P : Polynomial ℂ := ∑ i ∈ range (m + 1), Polynomial.monomial i ((i.factorial : ℂ)⁻¹ * zv S i)
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.1.ne'
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
      ((range (m + 1)).image fun t : ℕ => -((z : ℂ) / ((t + 2 : ℕ) : ℂ))) ?_ ?_
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      have ht' := mem_range.mp ht
      have h := key (t + 2) (by omega) (by omega)
      rw [zv_ex] at h
      rw [Polynomial.eval_finsetSum]
      refine Eq.trans (sum_congr rfl fun i _ => ?_) h
      rw [Polynomial.eval_monomial]
      push_cast
      ring
    · rw [card_image_of_injective, card_range]
      · refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
        exact (Polynomial.natDegree_monomial_le _).trans (by have := mem_range.mp hi; omega)
      · intro a b hab
        have ha : ((a + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : a + 2 ≠ 0)
        have hb : ((b + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : b + 2 ≠ 0)
        have h1 := neg_injective hab
        rw [div_eq_div_iff ha hb] at h1
        have h2 := mul_left_cancel₀ hzC h1
        have h3 : b + 2 = a + 2 := by exact_mod_cast h2
        omega
  intro i hi
  have h := congrArg (fun Q : Polynomial ℂ => Q.coeff i) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
    Finsupp.single_apply] at h
  rw [sum_ite_eq' (range (m + 1)) i, if_pos (mem_range.mpr (by omega))] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by exact_mod_cast i.factorial_ne_zero))

/-! ### Two low elements without a pinned pair -/

lemma one_motions {k : ℕ} (hk : 0 < k) {l h : ℤ} (hl : l ≠ 0) (hh : h ≠ 0) (H : Wv)
    (h0 : insW k 0 (motW l (motW h H)) 0 (fun _ => 0) = 0) :
    (l : ℂ) * H 1 (fun _ => l) = ((l + h : ℤ) : ℂ) * H 1 (fun _ => l + h) := by
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hu : ∀ (a : Fin 1 → ℤ) (u : Fin 1) (b : ℤ), Function.update a u b = fun _ => b := by
    intro a u b; funext x; rw [Subsingleton.elim x u, Function.update_self]
  have hc : (Fin.cons (α := fun _ => ℤ) 0 fun _ => 0 : Fin 1 → ℤ) = fun _ => 0 := by
    funext u; exact Fin.cases rfl (fun i => i.elim0) u
  rw [insW_apply, if_pos hk, hc, motW_apply, Fin.sum_univ_one, hu, motW_apply, motW_apply,
    Fin.sum_univ_one, Fin.sum_univ_one, hu, hu] at h0
  simp only [Int.cast_zero, zero_mul, zero_add, zero_sub] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hlC)
  have h2 := (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left hlC
  have h3 := (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hhC)
  exact sub_eq_zero.mp h3

lemma QZ.shift {m n₀ : ℕ} (hm : 0 < m) (hn : 0 < n₀) {v : Wv} (h : QZ m n₀ v) {E : List (ℤ × ℚ)}
    (hE : AdmE E) {a : ℤ} (ha : 0 < a) :
    ((-n₀ : ℤ) : ℂ) * stE m v E 1 (fun _ => -n₀) = (a : ℂ) * stE m v E 1 fun _ => a := by
  set l : ℤ := -n₀ with hl
  have hl0 : l < 0 := by omega
  set q : ℤ := a - l with hq
  have hq0 : 0 < q := by omega
  have hlQ : (l : ℚ) < 0 := by exact_mod_cast hl0
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq0
  have hlq : -(l : ℚ) < q := by have : -l < q := by omega
                                exact_mod_cast this
  set σ : ℚ := (E.map fun e => (e.1 : ℚ) / e.2).sum with hσ
  let r : ℕ → ℚ := fun n => -q / (l / 2 + σ / n)
  have hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (-q / (l / 2) : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => ((l : ℝ) / 2 + (σ : ℝ) / n)) atTop (𝓝 ((l : ℝ) / 2)) := by
      simpa using (tendsto_const_nhds (x := (l : ℝ) / 2)).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hlR : (l : ℝ) / 2 ≠ 0 := by
      have : (l : ℝ) ≠ 0 := by exact_mod_cast hl0.ne
      exact div_ne_zero this two_ne_zero
    refine ((tendsto_const_nhds (x := -(q : ℝ))).div h1 hlR).congr fun n => ?_
    simp only [r]; push_cast; rfl
  have hr2 : (2 : ℝ) < -q / (l / 2) := by
    have hlR : (l : ℝ) < 0 := by exact_mod_cast hl0
    have h1 : -(l : ℝ) < q := by exact_mod_cast hlq
    rw [lt_div_iff_of_neg (by linarith)]
    linarith
  have hy : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [Complex.ofReal_zero] at this
    exact this
  have hrC : Tendsto (fun n => (((r n : ℚ) : ℝ) : ℂ)) atTop (𝓝 ((-q / (l / 2) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hr
  have hEbig : ∀ᶠ n : ℕ in atTop, ∀ p ∈ E, (-q / (l / 2) : ℝ) + 1 < (p.2 : ℝ) * n := by
    have : ∀ᶠ n : ℕ in atTop, ∀ p ∈ E.toFinset, (-q / (l / 2) : ℝ) + 1 < (p.2 : ℝ) * n := by
      rw [Filter.eventually_all_finset]
      intro p hp
      have hp0 : (0 : ℝ) < p.2 := by exact_mod_cast (hE.2.2 p (List.mem_toFinset.mp hp)).1
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp0).eventually_gt_atTop _
    exact this.mono fun n hn p hp => hn p (List.mem_toFinset.mpr hp)
  have h2 := two_low m hl0.ne hq0.ne' (stE m v E) hy (tendsto_const_nhds (x := ((2 : ℝ) : ℂ))) hrC
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact_mod_cast inv_ne_zero this) 0 (fun _ => 0) (by
      filter_upwards [hEbig, hr.eventually_lt_const (lt_add_one _), hr.eventually_const_lt hr2,
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((-q / (l / 2) : ℝ) + 1)]
        with n g1 g2 g3 g4
      have hn0 : (0 : ℝ) < n := by linarith
      have hn0Q : (0 : ℚ) < n := by exact_mod_cast hn0
      have g3Q : (2 : ℚ) < r n := by exact_mod_cast g3
      rw [wRun_two m (inv_ne_zero hn0.ne') two_ne_zero (by linarith)]
      refine mul_eq_zero_of_right _ ?_
      have hL : E ++ [(q, r n / n), (l, 2 / n)] = (E ++ [(q, r n / n)]) ++ [(l, 2 / (n : ℚ))] := by
        simp
      have hrn : ∀ p ∈ E, r n / n < p.2 := by
        intro p hp
        rw [div_lt_iff₀ hn0Q]
        have := (g2.trans (g1 p hp)); exact_mod_cast this
      have hrn1 : r n / n < 1 := by
        rw [div_lt_one hn0Q]
        have := g2.trans g4; exact_mod_cast this
      have h2n : (2 : ℚ) / n < r n / n := div_lt_div_of_pos_right g3Q hn0Q
      have hadm : AdmE ((E ++ [(q, r n / n)]) ++ [(l, 2 / (n : ℚ))]) := by
        refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨List.pairwise_append.mpr
          ⟨hE.2.1, List.pairwise_singleton _ _, ?_⟩, List.pairwise_singleton _ _, ?_⟩, fun p hp => ?_⟩
        · rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · exact hE.1 p hp
            · rw [List.mem_singleton.mp hp]; exact hq0.ne'
          · rw [List.mem_singleton.mp hp]; exact hl0.ne
        · intro p hp p' hp'
          rw [List.mem_singleton.mp hp']; exact hrn p hp
        · intro p hp p' hp'
          rw [List.mem_singleton.mp hp']
          rcases List.mem_append.mp hp with hp | hp
          · exact h2n.trans (hrn p hp)
          · rw [List.mem_singleton.mp hp]; exact h2n
        · rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · exact hE.2.2 p hp
            · rw [List.mem_singleton.mp hp]
              exact ⟨div_pos (by linarith) hn0Q, hrn1⟩
          · rw [List.mem_singleton.mp hp]
            exact ⟨div_pos two_pos hn0Q, h2n.trans hrn1⟩
      have hz := h (E ++ [(q, r n / n)]) l (2 / n) hadm (by rw [hl]; exact (dvd_refl _).neg_right) (by
        have hd : (l : ℚ) / 2 + σ / n ≠ 0 := by
          intro h0
          have : r n = 0 := by simp only [r]; rw [h0, div_zero]
          linarith
        have h5 : (q : ℚ) / (r n / n) = n * -(l / 2 + σ / n) := by
          simp only [r]; field_simp
        rw [List.map_append, List.map_append, List.sum_append, List.sum_append, ← hσ]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [h5]; field_simp; ring)
      have h6 : wRun m (n : ℝ)⁻¹ 0 [(q, (r n : ℝ) * (n : ℝ)⁻¹), (l, 2 * (n : ℝ)⁻¹)] (stE m v E) =
          ex (insW m 0) ((-(n : ℝ)⁻¹ : ℝ) : ℂ)
            (stE m v ((E ++ [(q, r n / n)]) ++ [(l, 2 / (n : ℚ))])) := by
        rw [wRun_level]
        congr 1
        rw [← hL]
        unfold stE
        rw [List.map_append, wRun_append]
        congr 1
        simp only [List.map_cons, List.map_nil]
        push_cast
        simp only [div_eq_mul_inv]
      rw [h6]
      change zv _ 0 = 0
      rw [zv_ex]
      exact sum_eq_zero fun i hi => by
        rw [hz i (by have := mem_range.mp hi; omega), mul_zero])
  have h3 := one_motions hm hl0.ne hq0.ne' _ h2.2
  have h4 : l + q = a := by omega
  rwa [h4] at h3

/-- The relation between the frequencies `1` and `2` of the last letter. -/
theorem QZ.free {m n₀ : ℕ} (hn : 0 < n₀) {v : Wv} (h : QZ (m + 1) n₀ v) (hv : Hom (m + 1) v)
    (hv0 : ∀ ξ : ℤ, ξ ≠ 0 → motW ξ v = 0) (L : Fin m → ℤ) :
    2 * v (m + 1) (Fin.snoc (α := fun _ => ℤ) L 2) = v (m + 1) (Fin.snoc (α := fun _ => ℤ) L 1) := by
  let φ : Wv →ₗ[ℂ] ℂ :=
    { toFun := fun u => 2 * u 1 (fun _ => 2) - u 1 fun _ => 1
      map_add' := fun a b => by simp only [Pi.add_apply]; ring
      map_smul' := fun c a => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hf : ∀ l : List ℤ, φ (insL (m + 1) v l) = 0 := by
    refine free_words (d := 1) hv hv0 (fun m' hm' u hu => ?_) fun E hE => ?_
    · change 2 * u 1 _ - u 1 _ = 0
      rw [hu 1 _ (by exact_mod_cast hm'.symm), hu 1 _ (by exact_mod_cast hm'.symm)]; ring
    · have h1 := h.shift (Nat.succ_pos m) hn hE (a := 1) one_pos
      have h2 := h.shift (Nat.succ_pos m) hn hE (a := 2) two_pos
      rw [h1] at h2
      change 2 * stE (m + 1) v E 1 _ - stE (m + 1) v E 1 _ = 0
      push_cast at h2
      linear_combination -h2
  have key : ∀ (n : ℕ) (u : Wv), n ≤ m → (∀ l : List ℤ, φ (insL (m + 1) u l) = 0) →
      ∀ L : Fin n → ℤ, 2 * u (n + 1) (Fin.snoc (α := fun _ => ℤ) L 2) =
        u (n + 1) (Fin.snoc (α := fun _ => ℤ) L 1) := by
    intro n
    induction n with
    | zero =>
      intro u _ hu L
      have e : ∀ b : ℤ, (Fin.snoc (α := fun _ => ℤ) L b : Fin 1 → ℤ) = fun _ => b := by
        intro b; funext i
        refine Fin.lastCases ?_ (fun j => j.elim0) i
        rw [Fin.snoc_last]
      rw [e, e]
      exact sub_eq_zero.mp (hu [])
    | succ n ih =>
      intro u hn' hu L
      have h1 := ih (insW (m + 1) (L 0) u) (by omega) (fun l => by rw [← insL_snoc]; exact hu _)
        (Fin.tail L)
      rw [insW_apply, insW_apply, if_pos (by omega), if_pos (by omega), Fin.cons_snoc_eq_snoc_cons,
        Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail] at h1
      exact h1
  exact key m v le_rfl hf L

end LehmerLim
