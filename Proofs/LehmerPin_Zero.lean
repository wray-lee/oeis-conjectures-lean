import Proofs.LehmerPin_Word
import Proofs.LehmerPin_Join

/-!
# Two low elements

The adjacent pair and the two elements that balance it move to the position `0` together. The two
leading coefficients of the limit functional give two exact conditions (`low_core`).
-/

open Finset Module Filter Topology

namespace LehmerLim

/-! ### Continuity of the operators -/

lemma continuous_insW (k : ℕ) (η : ℤ) : Continuous (insW k η) := by
  refine continuous_pi fun j => continuous_pi fun a => ?_
  simp only [insW_apply]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply (j + 1))
  · exact continuous_const

lemma continuous_motW (ξ : ℤ) : Continuous (motW ξ) := by
  refine continuous_pi fun j => continuous_pi fun a => ?_
  simp only [motW_apply]
  refine continuous_finsetSum _ fun u _ => continuous_const.mul (Continuous.sub ?_ ?_)
  · exact continuous_const.mul ((continuous_apply _).comp (continuous_apply j))
  · exact continuous_const.mul ((continuous_apply _).comp (continuous_apply j))

lemma continuous_insW_pow (k n : ℕ) : Continuous (insW k 0 ^ n : End ℂ Wv) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => rw [pow_succ']; exact (continuous_insW k 0).comp ih

/-- The difference quotient of the exponential. -/
noncomputable def exq (k : ℕ) (t : ℂ) : End ℂ Wv :=
  ∑ i ∈ range (k + 1), (t ^ i / ((i + 1).factorial : ℂ)) • insW k 0 ^ (i + 1)

lemma ex_eq_exq (k : ℕ) (t : ℂ) (v : Wv) : ex (insW k 0) t v = v + t • exq k t v := by
  have h1 : insW k 0 ^ (k + 1 + 1) = 0 := by rw [pow_succ, insW_nilpotent, zero_mul]
  rw [ex_eq_sum h1, sum_range_succ', LinearMap.add_apply, add_comm, exq, ← LinearMap.smul_apply,
    smul_sum]
  congr 1
  · simp
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    ring

lemma tendsto_exq {k : ℕ} {t : ℕ → ℂ} (ht : Tendsto t atTop (𝓝 0)) {v : ℕ → Wv} {v0 : Wv}
    (hv : Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun n => exq k (t n) (v n)) atTop (𝓝 (insW k 0 v0)) := by
  have h1 : insW k 0 v0 = ∑ i ∈ range (k + 1), ((0 : ℂ) ^ i / ((i + 1).factorial : ℂ)) •
      (insW k 0 ^ (i + 1)) v0 := by
    rw [sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [hi]]
    simp
  rw [h1]
  simp only [exq, LinearMap.sum_apply, LinearMap.smul_apply]
  exact tendsto_finsetSum _ fun i _ => ((ht.pow i).div_const _).smul
    (((continuous_insW_pow k (i + 1)).tendsto v0).comp hv)

lemma tendsto_ex {k : ℕ} {t : ℕ → ℂ} (ht : Tendsto t atTop (𝓝 0)) {v : ℕ → Wv} {v0 : Wv}
    (hv : Tendsto v atTop (𝓝 v0)) : Tendsto (fun n => ex (insW k 0) (t n) (v n)) atTop (𝓝 v0) := by
  simp only [ex_eq_exq]
  simpa using hv.add (ht.smul (tendsto_exq (k := k) ht hv))

lemma tendsto_elem {k : ℕ} (ξ : ℤ) {t : ℕ → ℂ} (ht : Tendsto t atTop (𝓝 0)) {v : ℕ → Wv} {v0 : Wv}
    (hv : Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun n => (t n • insW k ξ + motW ξ) (v n)) atTop (𝓝 (motW ξ v0)) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  simpa using (ht.smul (((continuous_insW k ξ).tendsto v0).comp hv)).add
    (((continuous_motW ξ).tendsto v0).comp hv)

/-- The two leading coefficients for two low elements. -/
theorem two_low (k : ℕ) {l h : ℤ} (hl : l ≠ 0) (hh : h ≠ 0) (H : Wv) {y s r : ℕ → ℂ} {s0 r0 : ℂ}
    (hy : Tendsto y atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 s0)) (hr : Tendsto r atTop (𝓝 r0))
    (hy0 : ∀ᶠ n in atTop, y n ≠ 0) (j : ℕ) (a : Fin j → ℤ)
    (h0 : ∀ᶠ n in atTop, (ex (insW k 0) (y n * (s n - 1)) (((y n * s n) • insW k l + motW l)
      (ex (insW k 0) (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H))))) j a = 0) :
    motW l (motW h H) j a = 0 ∧ insW k 0 (motW l (motW h H)) j a = 0 := by
  have z1 : Tendsto (fun n => y n * (s n - 1)) atTop (𝓝 0) := by
    simpa using hy.mul (hs.sub_const 1)
  have z2 : Tendsto (fun n => y n * s n) atTop (𝓝 0) := by simpa using hy.mul hs
  have z3 : Tendsto (fun n => y n * (r n - s n)) atTop (𝓝 0) := by simpa using hy.mul (hr.sub hs)
  have z4 : Tendsto (fun n => y n * r n) atTop (𝓝 0) := by simpa using hy.mul hr
  have z5 : Tendsto (fun n => y n * -r n) atTop (𝓝 0) := by simpa using hy.mul hr.neg
  -- the successive vectors
  have v5 := tendsto_ex (k := k) z5 (tendsto_const_nhds (x := H))
  have v4 := tendsto_elem (k := k) h z4 v5
  have v3 := tendsto_ex (k := k) z3 v4
  have v2 := tendsto_elem (k := k) l z2 v3
  have v1 := tendsto_ex (k := k) z1 v2
  have ev : ∀ {v : ℕ → Wv} {v0 : Wv}, Tendsto v atTop (𝓝 v0) →
      Tendsto (fun n => v n j a) atTop (𝓝 (v0 j a)) := fun {v v0} hv =>
    ((show Continuous fun w : Wv => w j a from
      (continuous_apply a).comp (continuous_apply j)).tendsto v0).comp hv
  have first : motW l (motW h H) j a = 0 :=
    tendsto_nhds_unique (ev v1) (tendsto_const_nhds.congr' (h0.mono fun n hn => hn.symm))
  refine ⟨first, ?_⟩
  -- the difference quotients
  have q1 := (hs.sub_const 1).smul (tendsto_exq (k := k) z1 v2)
  have q2 := hs.smul (((continuous_insW k l).tendsto _).comp v3)
  have q3 := (hr.sub hs).smul (((continuous_motW l).tendsto _).comp (tendsto_exq (k := k) z3 v4))
  have q4 := hr.smul (((continuous_motW l).tendsto _).comp (((continuous_insW k h).tendsto _).comp v5))
  have q5 := hr.neg.smul (((continuous_motW l).tendsto _).comp (((continuous_motW h).tendsto _).comp
    (tendsto_exq (k := k) z5 (tendsto_const_nhds (x := H)))))
  have q := ev ((((q1.add q2).add q3).add q4).add q5)
  have hq : (fun n => (((((s n - 1) • exq k (y n * (s n - 1)) (((y n * s n) • insW k l + motW l)
      (ex (insW k 0) (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H)))) +
      s n • insW k l (ex (insW k 0) (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H)))) +
      (r n - s n) • motW l (exq k (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H)))) +
      r n • motW l (insW k h (ex (insW k 0) (y n * -r n) H))) +
      (-r n) • motW l (motW h (exq k (y n * -r n) H))) j a) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [h0, hy0] with n hn hyn
    have h5 := ex_eq_exq k (y n * -r n) H
    have h3 := ex_eq_exq k (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H))
    have h1 := ex_eq_exq k (y n * (s n - 1)) (((y n * s n) • insW k l + motW l)
      (ex (insW k 0) (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H))))
    have key : ex (insW k 0) (y n * (s n - 1)) (((y n * s n) • insW k l + motW l)
      (ex (insW k 0) (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H)))) = motW l (motW h H) + y n •
      (((((s n - 1) • exq k (y n * (s n - 1)) (((y n * s n) • insW k l + motW l)
      (ex (insW k 0) (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H)))) +
      s n • insW k l (ex (insW k 0) (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H)))) +
      (r n - s n) • motW l (exq k (y n * (r n - s n)) (((y n * r n) • insW k h + motW h)
        (ex (insW k 0) (y n * -r n) H)))) +
      r n • motW l (insW k h (ex (insW k 0) (y n * -r n) H))) +
      (-r n) • motW l (motW h (exq k (y n * -r n) H))) := by
      set v5' := ex (insW k 0) (y n * -r n) H with e5
      set v4' := ((y n * r n) • insW k h + motW h) v5' with e4
      set v3' := ex (insW k 0) (y n * (r n - s n)) v4' with e3
      set v2' := ((y n * s n) • insW k l + motW l) v3' with e2
      have e2' : v2' = (y n * s n) • insW k l v3' + motW l v3' := rfl
      have e4' : v4' = (y n * r n) • insW k h v5' + motW h v5' := rfl
      have m3 : motW l v3' = motW l v4' + (y n * (r n - s n)) •
          motW l (exq k (y n * (r n - s n)) v4') := by rw [h3, map_add, map_smul]
      have m4 : motW l v4' = (y n * r n) • motW l (insW k h v5') + motW l (motW h v5') := by
        rw [e4', map_add, map_smul]
      have m5 : motW l (motW h v5') = motW l (motW h H) + (y n * -r n) •
          motW l (motW h (exq k (y n * -r n) H)) := by
        rw [h5, map_add, map_smul, map_add, map_smul]
      rw [h1]
      nth_rewrite 1 [e2']
      rw [m3, m4, m5]
      module
    rw [key, Pi.add_apply, Pi.add_apply, first, zero_add, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul] at hn
    exact (mul_eq_zero.mp hn).resolve_left hyn
  have hlim := tendsto_nhds_unique q (tendsto_const_nhds.congr' hq.symm)
  have h2 := congrArg (fun T : End ℂ Wv => T H j a) ((ops_W k).second_order hl hh s0 r0)
  have e : ((((s0 - 1) • insW k 0 (motW l (motW h H)) + s0 • insW k l (motW h H)) +
      (r0 - s0) • motW l (insW k 0 (motW h H))) + r0 • motW l (insW k h H) +
      (-r0) • motW l (motW h (insW k 0 H))) j a = -(insW k 0 (motW l (motW h H)) j a) := by
    refine Eq.trans ?_ h2
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact neg_eq_zero.mp (e.symm.trans hlim)

/-! ### Words of operators -/

lemma wRun_start (k : ℕ) (b y₀ : ℝ) (l : List (ℤ × ℝ)) (v : Wv) :
    wRun k b y₀ l v = wRun k b 0 l (ex (insW k 0) (y₀ : ℂ) v) := by
  have hN : IsNilpotent (insW k 0) := ⟨_, insW_nilpotent k⟩
  cases l with
  | nil =>
    rw [wRun, wRun, ← Module.End.mul_apply, ← ex_add hN]
    congr 2; push_cast; ring
  | cons q l =>
    obtain ⟨ξ, y⟩ := q
    rw [wRun, wRun, ← Module.End.mul_apply (ex (insW k 0) _) (ex (insW k 0) _), ← ex_add hN]
    congr 4; push_cast; ring

lemma wRun_append (k : ℕ) (b : ℝ) : ∀ (l₁ l₂ : List (ℤ × ℝ)) (y₀ : ℝ) (v : Wv),
    wRun k b y₀ (l₁ ++ l₂) v = wRun k b 0 l₂ (wRun k 0 y₀ l₁ v)
  | [], l₂, y₀, v => by rw [List.nil_append, wRun_start, wRun, sub_zero]
  | (ξ, y) :: l₁, l₂, y₀, v => by rw [List.cons_append, wRun, wRun, wRun_append k b l₁ l₂]

/-- The value at two low elements, without denominators. -/
lemma wRun_two (k : ℕ) {l h : ℤ} {y s r : ℝ} (hy : y ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0) (H : Wv) :
    ex (insW k 0) ((y : ℂ) * (s - 1)) ((((y : ℂ) * s) • insW k l + motW l)
      (ex (insW k 0) ((y : ℂ) * (r - s)) ((((y : ℂ) * r) • insW k h + motW h)
        (ex (insW k 0) ((y : ℂ) * -r) H)))) =
      ((y : ℂ) * s * (y * r)) • wRun k y 0 [(h, r * y), (l, s * y)] H := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have e : ∀ (t : ℝ) (ξ : ℤ) (v : Wv), (t : ℂ) ≠ 0 → ((y : ℂ) * t) ≠ 0 →
      (((y : ℂ) * t) • insW k ξ + motW ξ) v =
        ((y : ℂ) * t) • (insW k ξ + ((t * y : ℝ) : ℂ)⁻¹ • motW ξ) v := by
    intro t ξ v ht hyt
    have h1 : ((y : ℂ) * t) * ((t * y : ℝ) : ℂ)⁻¹ = 1 := by
      push_cast; rw [mul_comm (t : ℂ), mul_inv_cancel₀ hyt]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, h1, one_smul]
  have e1 : ((y : ℂ) * (s - 1)) = ((s * y - y : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((y : ℂ) * (r - s)) = ((r * y - s * y : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((y : ℂ) * -r) = ((0 - r * y : ℝ) : ℂ) := by push_cast; ring
  rw [e s l _ hs' (mul_ne_zero hy' hs'), e r h _ hr' (mul_ne_zero hy' hr'), e1, e2, e3]
  simp only [map_smul, smul_smul]
  rfl

/-! ### Data given by a list -/

lemma ofFn_get_map {α β : Type*} (L : List α) (G : α → β) :
    List.ofFn (fun i => G (L.get i)) = L.map G := by
  conv_rhs => rw [← List.ofFn_get L]
  rw [List.map_ofFn]; rfl

lemma sum_get_map {α β : Type*} [AddCommMonoid β] (L : List α) (G : α → β) :
    ∑ i, G (L.get i) = (L.map G).sum := by rw [← ofFn_get_map, List.sum_ofFn]

/-- The word of operators vanishes at all balanced data. -/
def BalZero (k : ℕ) (w : Wv) : Prop :=
  ∀ e : PinData, wRun k e.y 1 e.word w 2 ![e.f, e.g] = 0

lemma balZero_of_limPin {k : ℕ} (hk : 2 ≤ k) {c : Equiv.Perm (Fin k) → ℂ} (hc : c ∈ limPin k hk) :
    BalZero k (fourW k c) := by
  intro e
  have h := (mem_limPin hk).mp hc e
  rwa [PinData.val, dRunB_ch k c _ _ fun q hq => ?_] at h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact e.bal.ne i

/-- Vanishing at balanced data given by a list of triples (frequency, ratio, group), when the ratios
in one of the groups are integers. -/
theorem wRun_zero_of_list {k : ℕ} {w : Wv} (hw : BalZero k w)
    (L : List (ℤ × ℚ × Bool)) (hanti : L.Pairwise fun p q => q.2.1 < p.2.1)
    (h1 : ∀ p ∈ L, 1 < p.2.1) (hne : ∀ p ∈ L, p.1 ≠ 0) (b : Bool)
    (hint : ∀ p ∈ L, p.2.2 = b → ∃ t : ℕ, p.2.1 = t) {f g : ℤ} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf : (L.map fun p => if p.2.2 then 0 else (p.1 : ℚ) / p.2.1).sum + f = 0)
    (hg : (L.map fun p => if p.2.2 then (p.1 : ℚ) / p.2.1 else 0).sum + g = 0)
    {y : ℝ} (hy : 0 < y) (hy1 : y < 1) (hlt : ∀ p ∈ L, (p.2.1 : ℝ) * y < 1) :
    wRun k y 1 (L.map fun p => (p.1, (p.2.1 : ℝ) * y)) w 2 ![f, g] = 0 := by
  have hD : ∀ i : Fin L.length, ∃ t : ℕ,
      (L.get i).2.1 * ((∏ j, (L.get j).2.1.den : ℕ) : ℚ) = t := by
    intro i
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (L.get j).2.1.den) (mem_univ i)
    have hpos : 0 < (L.get i).2.1.num := Rat.num_pos.mpr (zero_lt_one.trans (h1 _ (L.get_mem i)))
    refine ⟨(L.get i).2.1.num.toNat * m, ?_⟩
    rw [hm]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm
  have hDpos : 0 < ∏ j, (L.get j).2.1.den := Finset.prod_pos fun j _ => (L.get j).2.1.den_pos
  let e : PinData :=
    { r := L.length
      ρ := fun i => (L.get i).2.1
      s := fun i => (L.get i).2.2
      ξ := fun i => (L.get i).1
      f := f
      g := g
      y := y
      bal :=
        { anti := fun i j hij => List.pairwise_iff_get.mp hanti i j hij
          one_lt := fun i => h1 _ (L.get_mem i)
          ne := fun i => hne _ (L.get_mem i)
          cop := by
            cases b with
            | true =>
              refine ⟨_, 1, hDpos, one_pos, Nat.coprime_one_right _, fun i => ?_⟩
              by_cases hs : (L.get i).2.2 = true
              · obtain ⟨t, ht⟩ := hint _ (L.get_mem i) hs
                exact ⟨t, by rw [if_pos hs, ht]; simp⟩
              · rw [if_neg hs]; exact hD i
            | false =>
              refine ⟨1, _, one_pos, hDpos, Nat.coprime_one_left _, fun i => ?_⟩
              by_cases hs : (L.get i).2.2 = true
              · rw [if_pos hs]; exact hD i
              · obtain ⟨t, ht⟩ := hint _ (L.get_mem i) (by simpa using hs)
                exact ⟨t, by rw [if_neg hs, ht]; simp⟩
          sum_f := by
            rw [sum_get_map L fun p => if p.2.2 then 0 else (p.1 : ℚ) / p.2.1]; exact hf
          sum_g := by
            rw [sum_get_map L fun p => if p.2.2 then (p.1 : ℚ) / p.2.1 else 0]; exact hg }
      hf := hf0
      hg := hg0
      hy := hy
      hy1 := hy1
      lt_one := fun i => hlt _ (L.get_mem i) }
  have h := hw e
  have hL : e.word = L.map fun p => (p.1, (p.2.1 : ℝ) * y) :=
    ofFn_get_map L fun p => (p.1, (p.2.1 : ℝ) * y)
  rwa [hL] at h

/-- The two conditions at the position `0`: the functional runs through the elements `E`, and then
the two elements that balance the pair move it. -/
theorem low_core {k : ℕ} {w : Wv} (hw : BalZero k w) {f g : ℤ}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (E : List (ℤ × ℚ)) (hEne : ∀ p ∈ E, p.1 ≠ 0)
    (hEanti : E.Pairwise fun p q => q.2 < p.2) (hE0 : ∀ p ∈ E, 0 < p.2 ∧ p.2 < 1) (b : Bool)
    {pl ph : ℤ} (hl : pl ≠ 0) (hh : ph ≠ 0) (bl bh : Bool) {s r : ℕ → ℚ} {s0 r0 : ℝ}
    (hs : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 s0)) (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 r0))
    (h1 : 1 < s0) (hsr : s0 < r0)
    (hint : ∀ᶠ n in atTop, (bl = b → ∃ t : ℕ, s n = t) ∧ (bh = b → ∃ t : ℕ, r n = t))
    (hsf : ∀ᶠ n : ℕ in atTop, (E.map fun p => if !b then 0 else (p.1 : ℚ) / (p.2 * n)).sum +
      ((if bh then 0 else (ph : ℚ) / r n) + (if bl then 0 else (pl : ℚ) / s n)) + f = 0)
    (hsg : ∀ᶠ n : ℕ in atTop, (E.map fun p => if !b then (p.1 : ℚ) / (p.2 * n) else 0).sum +
      ((if bh then (ph : ℚ) / r n else 0) + (if bl then (pl : ℚ) / s n else 0)) + g = 0) :
    motW pl (motW ph (wRun k 0 1 (E.map fun p => (p.1, (p.2 : ℝ))) w)) 2 ![f, g] = 0 ∧
      insW k 0 (motW pl (motW ph (wRun k 0 1 (E.map fun p => (p.1, (p.2 : ℝ))) w)))
        2 ![f, g] = 0 := by
  have hc1 : ∀ {u : ℕ → ℚ} {u0 : ℝ}, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 u0) →
      Tendsto (fun n => (((u n : ℚ) : ℝ) : ℂ)) atTop (𝓝 (u0 : ℂ)) := fun {u u0} hu =>
    (Complex.continuous_ofReal.tendsto u0).comp hu
  have hy : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [Complex.ofReal_zero] at this
    exact this
  have hEbig : ∀ᶠ n : ℕ in atTop, ∀ p ∈ E, r0 + 1 < (p.2 : ℝ) * n := by
    have : ∀ᶠ n : ℕ in atTop, ∀ p ∈ E.toFinset, r0 + 1 < (p.2 : ℝ) * n := by
      rw [Filter.eventually_all_finset]
      intro p hp
      have hp0 : (0 : ℝ) < p.2 := by exact_mod_cast (hE0 p (List.mem_toFinset.mp hp)).1
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp0).eventually_gt_atTop _
    exact this.mono fun n hn p hp => hn p (List.mem_toFinset.mpr hp)
  have hr1 : ∀ᶠ n in atTop, (r n : ℝ) < r0 + 1 := hr.eventually_lt_const (by linarith)
  have hs1 : ∀ᶠ n in atTop, (1 : ℝ) < s n := hs.eventually_const_lt h1
  have hsr1 : ∀ᶠ n in atTop, (s n : ℝ) < r n := hs.eventually_lt hr hsr
  have hbig : ∀ᶠ n : ℕ in atTop, r0 + 1 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop _
  refine two_low k hl hh _ hy (hc1 hs) (hc1 hr) ?_ 2 ![f, g] ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact_mod_cast inv_ne_zero this
  · filter_upwards [hEbig, hr1, hs1, hsr1, hbig, hint, hsf, hsg] with n g1 g2 g3 g4 g5 g6 g7 g8
    have hn0 : (0 : ℝ) < n := by linarith
    have hr2 : (1 : ℝ) < r n := g3.trans g4
    rw [wRun_two k (inv_ne_zero hn0.ne') (by linarith) (by linarith), ← wRun_append]
    refine mul_eq_zero_of_right _ ?_
    have hL := wRun_zero_of_list hw
      ((E.map fun p => (p.1, p.2 * (n : ℚ), !b)) ++ [(ph, r n, bh), (pl, s n, bl)])
      ?_ ?_ ?_ b ?_ hf0 hg0 ?_ ?_ (inv_pos.mpr hn0) (inv_lt_one_of_one_lt₀ (by linarith)) ?_
    · convert hL using 3
      rw [List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply]
      congr 1
      push_cast
      field_simp
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · refine List.pairwise_map.mpr (hEanti.imp fun {p q} h => ?_)
        exact mul_lt_mul_of_pos_right h (by exact_mod_cast hn0)
      · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
        exact_mod_cast g4
      · intro p hp q hq
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        have h2 := g1 p' hp'
        have h3 : (q.2.1 : ℝ) ≤ r n := by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact le_rfl
          · rw [List.mem_singleton.mp hq]; exact g4.le
        have h4 : (q.2.1 : ℝ) < ((p'.2 * (n : ℚ) : ℚ) : ℝ) := by push_cast; linarith
        exact_mod_cast h4
    · intro p hp
      have : (1 : ℝ) < p.2.1 := by
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
          have := g1 p' hp'
          push_cast; linarith
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hr2
          · rw [List.mem_singleton.mp hp]; exact g3
      exact_mod_cast this
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        exact hEne p' hp'
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hh
        · rw [List.mem_singleton.mp hp]; exact hl
    · intro p hp hpb
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        exact absurd hpb (by simp)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact g6.2 hpb
        · rw [List.mem_singleton.mp hp] at hpb ⊢; exact g6.1 hpb
    · rw [List.map_append, List.map_map, List.sum_append]
      simpa [Function.comp_def] using g7
    · rw [List.map_append, List.map_map, List.sum_append]
      simpa [Function.comp_def] using g8
    · intro p hp
      rw [← div_eq_mul_inv, div_lt_one hn0]
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        have h2 : (p'.2 : ℝ) < 1 := by exact_mod_cast (hE0 p' hp').2
        push_cast
        nlinarith
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp only; linarith
        · rw [List.mem_singleton.mp hp]; simp only; linarith

end LehmerLim
