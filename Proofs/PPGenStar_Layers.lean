import Proofs.PPGenStar_Window
import Proofs.PermSC_Suffix

/-!
# r26 genstar 阶段 3：真层分离与全标签键（纸面 §9 `prop:genlayers`、`prop:genB` (i)）

记号：`K0 = genK0 b m0`、`B = genB b m0`、`ℓ* = lstar b m0`、`Δ* = genDelta b m0`，
坐标 `c < m0` 写成 `c = α* * K0 + β*`（`α* = c / K0`、`β* = c % K0`）。

- `sc_genstar_layers_ne`（纸面 `prop:genlayers`）：`X ≠ ∅` 时，`c ≢ c' (mod K0)` 的两坐标
  左商不同。路线同 r25 L3：取足够长（`ℓ ≥ ℓ*`）的接受后缀，两侧同余相减得
  `m0 ∣ (c' - c) b^ℓ`，`b^ℓ = B * w`，消去 `B` 再用 `gcd(K0, w) = 1`。
- `genstar_block_runCoord`（纸面 `(†*)`）：读长度 `ℓ*`、值 `E` 的块后，坐标变为
  `((β* b^{ℓ*} + E) mod m0, Φ(α* Δ* + g*_{β*}(E)) t)`。
- `genstar_coordLang_eq_iff_key`（纸面 `prop:genB` (i)）：`X ≠ ∅` 时两坐标左商相等
  当且仅当全标签键 `𝒦 = (β*, Ψ*, a0, (S_ℓ)_{1 ≤ ℓ < ℓ*})` 相等。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

variable {σ : Type*}

/-! ## 标签成分的定义 -/

/-- 短后缀签名 `S_ℓ(c, t) = {e < b^ℓ : (c b^ℓ + e) mod m0 = r ∧ Φ(⌊(c b^ℓ + e)/m0⌋) t ∈ F}`。 -/
def genStarSig (b m0 r : ℕ) (δ : ℕ → Equiv.Perm σ) (F : Set σ) (c : ℕ) (t : σ) (ℓ : ℕ) :
    Set ℕ :=
  {e | e < b ^ ℓ ∧ (c * b ^ ℓ + e) % m0 = r ∧ run b δ ((c * b ^ ℓ + e) / m0) t ∈ F}

/-- 接受位 `a0(c, t) = [c = r ∧ t ∈ F]`。 -/
noncomputable def genStarBit (r c : ℕ) (F : Set σ) (t : σ) : Bool := by
  classical
  exact decide (c = r ∧ t ∈ F)

/-- 第 `β*` 层的 `ℓ*` 步完整值域窗口 `I*_{β*}`。 -/
noncomputable def genStarW (b m0 β : ℕ) (hb : 0 < b) : GenStarWindow b m0 β (lstar b m0) :=
  genStarWindow b m0 β (lstar b m0) (pow_pos hb _)

/-- 标签值类型：`(Ψ*, a0, (S_ℓ)_{1 ≤ ℓ < ℓ*})`。 -/
abbrev GenStarLabelTy (τ : Type*) (b m0 β : ℕ) (hb : 0 < b) : Type _ :=
  (Fin ((genStarW b m0 β hb).U - (genStarW b m0 β hb).L) → τ) × Bool ×
    ({ℓ : ℕ // 1 ≤ ℓ ∧ ℓ < lstar b m0} → Set ℕ)

/-- 第 `β*` 层内坐标 `c = α* K0 + β*`、状态 `t` 的标签。 -/
noncomputable def genStarLabel (b m0 r β : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (α : ℕ) (t : σ) : GenStarLabelTy σ b m0 β hb :=
  (genStarPsi b m0 β (lstar b m0) (genStarW b m0 β hb) (genDelta b m0) α δ t,
    genStarBit r (α * genK0 b m0 + β) F t,
    fun ℓ => genStarSig b m0 r δ F (α * genK0 b m0 + β) t ℓ.val)

/-- 全标签键 `𝒦(c, t) = ⟨β*, (Ψ*, a0, (S_ℓ))⟩`。 -/
noncomputable def genStarKey (b m0 r : ℕ) (hb : 0 < b) (hK : 0 < genK0 b m0)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (z : Coord σ m0) :
    Σ β : Fin (genK0 b m0), GenStarLabelTy σ b m0 β.val hb :=
  ⟨⟨z.1.val % genK0 b m0, Nat.mod_lt _ hK⟩,
    genStarLabel b m0 r (z.1.val % genK0 b m0) hb δ F (z.1.val / genK0 b m0) z.2⟩

/-! ## 算术与读块引理 -/

/-- 纯算术：`m0 = K B`、`P = B D` 时
`(α K + β) P + E = m0 (α D + ⌊(β P + E)/m0⌋) + (β P + E) mod m0`。 -/
private lemma block_arith {m0 K B D P α β E : ℕ} (hm : m0 = K * B) (hp : P = B * D) :
    (α * K + β) * P + E = m0 * (α * D + (β * P + E) / m0) + (β * P + E) % m0 := by
  have hd := Nat.div_add_mod (β * P + E) m0
  calc (α * K + β) * P + E = m0 * (α * D) + (β * P + E) := by
        rw [hp, hm]; ring
    _ = m0 * (α * D) + (m0 * ((β * P + E) / m0) + (β * P + E) % m0) := by rw [hd]
    _ = m0 * (α * D + (β * P + E) / m0) + (β * P + E) % m0 := by ring

/-- 纸面 `(†*)`：`(α* K0 + β*) b^{ℓ*} + E = m0 (α* Δ* + g*_{β*}(E)) + ρ_{β*}(E)`。 -/
lemma genstar_block_eq {b m0 : ℕ} (hb : 0 < b) (hm0 : 0 < m0) (α β E : ℕ) :
    (α * genK0 b m0 + β) * b ^ lstar b m0 + E =
      m0 * (α * genDelta b m0 + genGstar b m0 β (lstar b m0) E) +
        (β * b ^ lstar b m0 + E) % m0 :=
  block_arith (m0_eq_genK0_mul_genB hm0.ne' hb.ne') (pow_lstar_eq b m0)

/-- 读词拼接。 -/
lemma runCoord_append {b m : ℕ} (δ : ℕ → Equiv.Perm σ) (hm : 0 < m)
    (v w : List (Fin b)) (z : Coord σ m) :
    runCoord b m δ hm (v ++ w) z = runCoord b m δ hm w (runCoord b m δ hm v z) := by
  induction v generalizing z with
  | nil => rfl
  | cons d ds ih => exact ih _

/-- 拼接词的成员判据：`v ++ w ∈ L(z) ↔ w ∈ L(runCoord v z)`。 -/
lemma mem_coordLang_append {b m r : ℕ} (δ : ℕ → Equiv.Perm σ) (F : Set σ) (hm : 0 < m)
    (v w : List (Fin b)) (z : Coord σ m) :
    v ++ w ∈ CoordLang b m δ F r hm z ↔ w ∈ CoordLang b m δ F r hm (runCoord b m δ hm v z) := by
  show (runCoord b m δ hm (v ++ w) z).1.val = r ∧ (runCoord b m δ hm (v ++ w) z).2 ∈ F ↔
    (runCoord b m δ hm w (runCoord b m δ hm v z)).1.val = r ∧
      (runCoord b m δ hm w (runCoord b m δ hm v z)).2 ∈ F
  rw [runCoord_append]

/-- 读长度 `ℓ*` 的块：坐标变为 `((β* b^{ℓ*} + E) mod m0, Φ(α* Δ* + g*_{β*}(E)) t)`。 -/
theorem genstar_block_runCoord {b m0 : ℕ} (hb2 : 2 ≤ b) (hm0 : 0 < m0)
    (δ : ℕ → Equiv.Perm σ) (hδ0 : δ 0 = 1) {α β : ℕ}
    (hc : α * genK0 b m0 + β < m0) (t : σ) (v : List (Fin b))
    (hv : v.length = lstar b m0) :
    runCoord b m0 δ hm0 v (⟨α * genK0 b m0 + β, hc⟩, t) =
      (⟨(β * b ^ lstar b m0 + val b v) % m0, Nat.mod_lt _ hm0⟩,
        run b δ (α * genDelta b m0 + genGstar b m0 β (lstar b m0) (val b v)) t) := by
  have hb : 0 < b := by omega
  rw [runCoord_apply b m0 δ hb2 hδ0 hm0 v, hv]
  have hblk := genstar_block_eq hb hm0 α β (val b v)
  refine Prod.ext (Fin.ext ?_) ?_
  · show ((α * genK0 b m0 + β) * b ^ lstar b m0 + val b v) % m0 =
      (β * b ^ lstar b m0 + val b v) % m0
    rw [hblk, Nat.mul_add_mod, Nat.mod_mod]
  · show run b δ (((α * genK0 b m0 + β) * b ^ lstar b m0 + val b v) / m0) t =
      run b δ (α * genDelta b m0 + genGstar b m0 β (lstar b m0) (val b v)) t
    rw [hblk, Nat.mul_add_div hm0, Nat.div_eq_of_lt (Nat.mod_lt _ hm0), add_zero]

/-! ## `prop:genlayers`：不同真层的坐标永不合并 -/

/-- 足够长的接受后缀（`X ≠ ∅`、可达）。 -/
private lemma exists_acc_long [Finite σ] {b m0 r : ℕ} (hb2 : 2 ≤ b) (hm0 : 0 < m0)
    (hr : r < m0) {δ : ℕ → Equiv.Perm σ} {c0 : σ} {F : Set σ} (hδ0 : δ 0 = 1)
    (hmin : MinimalPresenter b δ c0 F) (hne : (XP b δ c0 F).Nonempty)
    (c : ℕ) (t : σ) (L : ℕ) :
    ∃ ℓ, L ≤ ℓ ∧ ∃ e, e < b ^ ℓ ∧ (c * b ^ ℓ + e) % m0 = r ∧
      run b δ ((c * b ^ ℓ + e) / m0) t ∈ F := by
  have hacc : 0 < accP b δ c0 F := (accP_pos_iff hb2 hδ0 c0 F).2 hne
  obtain ⟨Nt, hNt⟩ := hmin.reachable t
  have hbeh_mem : beh b δ F t ∈ Cmin b δ c0 F := ⟨Nt, by simp only []; rw [hNt]⟩
  have hbeh_ne : (beh b δ F t).Nonempty := beh_nonempty hb2 hδ0 c0 F hacc hbeh_mem
  obtain ⟨ℓ0, hℓ0⟩ := exists_suffix_acc hb2 hδ0 F m0 r c hm0 hr hbeh_ne
  obtain ⟨e, he, hmod, hF⟩ := hℓ0 (max ℓ0 L) (le_max_left _ _)
  exact ⟨max ℓ0 L, le_max_right _ _, e, he, hmod, hF⟩

/-- 同余消去：`ℓ ≥ ℓ*` 且两侧 `(c b^ℓ + e) mod m0` 相同，则 `c ≡ c' (mod K0)`。 -/
private lemma genstar_mod_eq_of_cong {b m0 ℓ c c' e r : ℕ} (hb : 0 < b) (hm0 : 0 < m0)
    (hℓ : lstar b m0 ≤ ℓ) (h1 : (c * b ^ ℓ + e) % m0 = r)
    (h2 : (c' * b ^ ℓ + e) % m0 = r) :
    c % genK0 b m0 = c' % genK0 b m0 := by
  have hcong : c * b ^ ℓ ≡ c' * b ^ ℓ [MOD m0] := by
    have h : c * b ^ ℓ + e ≡ c' * b ^ ℓ + e [MOD m0] := by
      unfold Nat.ModEq
      rw [h1, h2]
    exact Nat.ModEq.add_right_cancel' e h
  obtain ⟨w, hw⟩ : genB b m0 ∣ b ^ ℓ :=
    (genB_dvd_pow_lstar b m0).trans (pow_dvd_pow b hℓ)
  have hm : m0 = genK0 b m0 * genB b m0 := m0_eq_genK0_mul_genB hm0.ne' hb.ne'
  have h2' : c * w * genB b m0 ≡ c' * w * genB b m0 [MOD genK0 b m0 * genB b m0] := by
    have e1 : c * b ^ ℓ = c * w * genB b m0 := by rw [hw]; ring
    have e2 : c' * b ^ ℓ = c' * w * genB b m0 := by rw [hw]; ring
    rw [← hm, ← e1, ← e2]
    exact hcong
  have h3 : c * w ≡ c' * w [MOD genK0 b m0] :=
    Nat.ModEq.mul_right_cancel' (genB_ne b m0) h2'
  have hwdvd : w ∣ b ^ ℓ := ⟨genB b m0, by rw [hw]; ring⟩
  have hcopw : Nat.Coprime (genK0 b m0) w :=
    (coprime_genK0_pow (ℓ := ℓ) hm0 hb).coprime_dvd_right hwdvd
  exact Nat.ModEq.cancel_right_of_coprime hcopw h3

/-- 纸面 `prop:genlayers`：`X ≠ ∅` 时，若 `c ≢ c' (mod K0)`，则 `Q(c, t) ≠ Q(c', t')`。
对一切 `b ≥ 2`、`m0 ≥ 1`、`r < m0` 成立，不需 `B_b(m0) ∣ b`。 -/
theorem sc_genstar_layers_ne [Finite σ]
    (b m0 r : ℕ) (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (z z' : Coord σ m0) (hmod : z.1.val % genK0 b m0 ≠ z'.1.val % genK0 b m0) :
    CoordLang b m0 δ F r hm0 z ≠ CoordLang b m0 δ F r hm0 z' := by
  obtain ⟨ℓ, hℓ, e, he, hmod1, hF1⟩ :=
    exists_acc_long hb2 hm0 hr hδ0 hmin hne z.1.val z.2 (lstar b m0)
  have hlen : (wordOfLen hb2 ℓ e).length = ℓ := wordOfLen_length hb2 he
  have hval : val b (wordOfLen hb2 ℓ e) = e := val_wordOfLen hb2 ℓ e
  have hv1 : wordOfLen hb2 ℓ e ∈ CoordLang b m0 δ F r hm0 z := by
    rw [mem_coordLang_iff b m0 δ F r hb2 hδ0 hm0, hlen, hval]
    exact ⟨hmod1, hF1⟩
  intro hlang
  rw [hlang] at hv1
  have hmod2 : (z'.1.val * b ^ ℓ + e) % m0 = r := by
    have h := ((mem_coordLang_iff b m0 δ F r hb2 hδ0 hm0 _ z').1 hv1).1
    rwa [hlen, hval] at h
  exact hmod (genstar_mod_eq_of_cong (by omega) hm0 hℓ hmod1 hmod2)

/-! ## `prop:genB` (i)：同真层内的全标签刻画 -/

private lemma genStarBit_eq_iff {r c c' : ℕ} {F : Set σ} {t t' : σ} :
    genStarBit r c F t = genStarBit r c' F t' ↔ ((c = r ∧ t ∈ F) ↔ (c' = r ∧ t' ∈ F)) := by
  unfold genStarBit
  exact decide_eq_decide

/-- 同一真层 `β* < K0` 内：`CoordLang` 相等当且仅当标签 `(Ψ*, a0, (S_ℓ))` 相等。 -/
theorem genstar_coordLang_eq_iff_label [Finite σ]
    (b m0 r : ℕ) (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hbeh_inj : Function.Injective (beh b δ F))
    {β α α' : ℕ}
    (hc : α * genK0 b m0 + β < m0) (hc' : α' * genK0 b m0 + β < m0)
    (t t' : σ) :
    CoordLang b m0 δ F r hm0 (⟨α * genK0 b m0 + β, hc⟩, t) =
      CoordLang b m0 δ F r hm0 (⟨α' * genK0 b m0 + β, hc'⟩, t') ↔
      genStarLabel b m0 r β (by omega) δ F α t = genStarLabel b m0 r β (by omega) δ F α' t' := by
  have hb : 0 < b := by omega
  have hB : 0 < b ^ lstar b m0 := pow_pos hb _
  have hW := genStarWindow_complete (b := b) (m0 := m0) (β := β) (Ls := lstar b m0) hB hm0
  unfold genStarLabel
  rw [Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · intro hlang
    refine ⟨?_, ?_, ?_⟩
    · -- Ψ*：读一个长度 ℓ* 的块后两侧第一坐标相同，故状态相等
      funext g
      have hgIco : (genStarW b m0 β hb).L + g.val ∈
          Finset.Ico (genStarW b m0 β hb).L (genStarW b m0 β hb).U := by
        rw [Finset.mem_Ico]
        have hLU := (genStarW b m0 β hb).L_lt_U
        have hg := g.isLt
        omega
      obtain ⟨E, hE, hgE⟩ := (hW _).1 hgIco
      let v := wordOfLen hb2 (lstar b m0) E
      have hvlen : v.length = lstar b m0 := wordOfLen_length hb2 hE
      have hvval : val b v = E := val_wordOfLen hb2 _ E
      have hstep : CoordLang b m0 δ F r hm0
            (runCoord b m0 δ hm0 v (⟨α * genK0 b m0 + β, hc⟩, t)) =
          CoordLang b m0 δ F r hm0
            (runCoord b m0 δ hm0 v (⟨α' * genK0 b m0 + β, hc'⟩, t')) := by
        ext w
        rw [← mem_coordLang_append, ← mem_coordLang_append, hlang]
      rw [genstar_block_runCoord hb2 hm0 δ hδ0 hc t v hvlen,
        genstar_block_runCoord hb2 hm0 δ hδ0 hc' t' v hvlen, hvval] at hstep
      have hbeh := (coordLang_eq_iff_beh b m0 δ F r hb2 hδ0 hm0 hr
        (z := (⟨(β * b ^ lstar b m0 + E) % m0, Nat.mod_lt _ hm0⟩,
          run b δ (α * genDelta b m0 + genGstar b m0 β (lstar b m0) E) t))
        (z' := (⟨(β * b ^ lstar b m0 + E) % m0, Nat.mod_lt _ hm0⟩,
          run b δ (α' * genDelta b m0 + genGstar b m0 β (lstar b m0) E) t')) rfl).1 hstep
      have hstate := hbeh_inj hbeh
      show run b δ (α * genDelta b m0 + (genStarW b m0 β hb).L + g.val) t =
        run b δ (α' * genDelta b m0 + (genStarW b m0 β hb).L + g.val) t'
      have hgE' : genGstar b m0 β (lstar b m0) E = (genStarW b m0 β hb).L + g.val := hgE
      rw [add_assoc, add_assoc, ← hgE']
      exact hstate
    · -- a0：空词
      rw [genStarBit_eq_iff]
      have hnil : ([] : List (Fin b)) ∈ CoordLang b m0 δ F r hm0 (⟨α * genK0 b m0 + β, hc⟩, t) ↔
          ([] : List (Fin b)) ∈ CoordLang b m0 δ F r hm0 (⟨α' * genK0 b m0 + β, hc'⟩, t') := by
        rw [hlang]
      exact hnil
    · -- S_ℓ：长度 ℓ 的词
      funext ℓ
      ext e
      show e < b ^ ℓ.val ∧ ((α * genK0 b m0 + β) * b ^ ℓ.val + e) % m0 = r ∧
          run b δ (((α * genK0 b m0 + β) * b ^ ℓ.val + e) / m0) t ∈ F ↔
        e < b ^ ℓ.val ∧ ((α' * genK0 b m0 + β) * b ^ ℓ.val + e) % m0 = r ∧
          run b δ (((α' * genK0 b m0 + β) * b ^ ℓ.val + e) / m0) t' ∈ F
      refine and_congr_right (fun he => ?_)
      have h1 := mem_coordLang_iff b m0 δ F r hb2 hδ0 hm0 (wordOfLen hb2 ℓ.val e)
        (⟨α * genK0 b m0 + β, hc⟩, t)
      have h2 := mem_coordLang_iff b m0 δ F r hb2 hδ0 hm0 (wordOfLen hb2 ℓ.val e)
        (⟨α' * genK0 b m0 + β, hc'⟩, t')
      rw [wordOfLen_length hb2 he, val_wordOfLen] at h1 h2
      exact h1.symm.trans ((Iff.of_eq (congrArg (fun L => wordOfLen hb2 ℓ.val e ∈ L) hlang)).trans h2)
  · rintro ⟨hpsi, hbit, hsig⟩
    ext v
    by_cases hlong : lstar b m0 ≤ v.length
    · -- 长词：先读长度 ℓ* 的前缀块，两侧坐标相同
      have hsplit := List.take_append_drop (lstar b m0) v
      have hv1len : (v.take (lstar b m0)).length = lstar b m0 := by
        rw [List.length_take]; omega
      have hE : val b (v.take (lstar b m0)) < b ^ lstar b m0 := by
        have := val_lt_base_pow_length hb2 (v.take (lstar b m0))
        rwa [hv1len] at this
      have hgIco := (hW (genGstar b m0 β (lstar b m0) (val b (v.take (lstar b m0))))).2
        ⟨_, hE, rfl⟩
      rw [Finset.mem_Ico] at hgIco
      have hrun : runCoord b m0 δ hm0 (v.take (lstar b m0)) (⟨α * genK0 b m0 + β, hc⟩, t) =
          runCoord b m0 δ hm0 (v.take (lstar b m0)) (⟨α' * genK0 b m0 + β, hc'⟩, t') := by
        rw [genstar_block_runCoord hb2 hm0 δ hδ0 hc t _ hv1len,
          genstar_block_runCoord hb2 hm0 δ hδ0 hc' t' _ hv1len]
        refine Prod.ext rfl ?_
        let gi : Fin ((genStarW b m0 β hb).U - (genStarW b m0 β hb).L) :=
          ⟨genGstar b m0 β (lstar b m0) (val b (v.take (lstar b m0))) -
            (genStarW b m0 β hb).L, by
            have h1 := hgIco.1
            have h2 := hgIco.2
            show genGstar b m0 β (lstar b m0) (val b (v.take (lstar b m0))) -
                (genStarWindow b m0 β (lstar b m0) hB).L <
              (genStarWindow b m0 β (lstar b m0) hB).U -
                (genStarWindow b m0 β (lstar b m0) hB).L
            omega⟩
        have hgi : (genStarW b m0 β hb).L + gi.val =
            genGstar b m0 β (lstar b m0) (val b (v.take (lstar b m0))) := by
          have h1 := hgIco.1
          show (genStarWindow b m0 β (lstar b m0) hB).L +
              (genGstar b m0 β (lstar b m0) (val b (v.take (lstar b m0))) -
                (genStarWindow b m0 β (lstar b m0) hB).L) =
            genGstar b m0 β (lstar b m0) (val b (v.take (lstar b m0)))
          omega
        have hpg := congrFun hpsi gi
        change run b δ (α * genDelta b m0 + (genStarW b m0 β hb).L + gi.val) t =
          run b δ (α' * genDelta b m0 + (genStarW b m0 β hb).L + gi.val) t' at hpg
        rw [add_assoc, add_assoc, hgi] at hpg
        exact hpg
      rw [← hsplit, mem_coordLang_append, mem_coordLang_append, hrun]
    · by_cases hzero : v.length = 0
      · -- 空词：接受位
        have hvnil : v = [] := List.eq_nil_of_length_eq_zero hzero
        subst hvnil
        exact genStarBit_eq_iff.1 hbit
      · -- 短词：签名 S_ℓ
        have hℓ1 : 1 ≤ v.length := by omega
        have hℓ2 : v.length < lstar b m0 := by omega
        have hS := congrFun hsig ⟨v.length, hℓ1, hℓ2⟩
        have hS' := Set.ext_iff.1 hS (val b v)
        have hvlt : val b v < b ^ v.length := val_lt_base_pow_length hb2 v
        rw [mem_coordLang_iff b m0 δ F r hb2 hδ0 hm0, mem_coordLang_iff b m0 δ F r hb2 hδ0 hm0]
        change val b v < b ^ v.length ∧
            ((α * genK0 b m0 + β) * b ^ v.length + val b v) % m0 = r ∧
              run b δ (((α * genK0 b m0 + β) * b ^ v.length + val b v) / m0) t ∈ F ↔
            val b v < b ^ v.length ∧
            ((α' * genK0 b m0 + β) * b ^ v.length + val b v) % m0 = r ∧
              run b δ (((α' * genK0 b m0 + β) * b ^ v.length + val b v) / m0) t' ∈ F at hS'
        exact (and_iff_right hvlt).symm.trans (hS'.trans (and_iff_right hvlt))

/-- 纸面 `prop:genB` (i)：`X ≠ ∅` 时，对一切坐标 `z, z'`，
`Q(z) = Q(z')` 当且仅当全标签键 `𝒦(z) = 𝒦(z')`。对一切 `b ≥ 2`、`m0 ≥ 1`、`r < m0` 成立。 -/
theorem genstar_coordLang_eq_iff_key [Finite σ]
    (b m0 r : ℕ) (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (hb : 0 < b) (hK : 0 < genK0 b m0) (z z' : Coord σ m0) :
    CoordLang b m0 δ F r hm0 z = CoordLang b m0 δ F r hm0 z' ↔
      genStarKey b m0 r hb hK δ F z = genStarKey b m0 r hb hK δ F z' := by
  obtain ⟨⟨c, hc⟩, t⟩ := z
  obtain ⟨⟨c', hc'⟩, t'⟩ := z'
  set α := c / genK0 b m0
  set α' := c' / genK0 b m0
  generalize hβdef : c % genK0 b m0 = β
  generalize hβ'def : c' % genK0 b m0 = β'
  have hcα : c = α * genK0 b m0 + β := by
    rw [← hβdef]; exact (Nat.div_add_mod' c _).symm
  have hcα' : c' = α' * genK0 b m0 + β' := by
    rw [← hβ'def]; exact (Nat.div_add_mod' c' _).symm
  have hcb : α * genK0 b m0 + β < m0 := by rw [← hcα]; exact hc
  have hcb' : α' * genK0 b m0 + β' < m0 := by rw [← hcα']; exact hc'
  have hz : (⟨⟨c, hc⟩, t⟩ : Coord σ m0) = (⟨α * genK0 b m0 + β, hcb⟩, t) :=
    Prod.ext (Fin.ext hcα) rfl
  have hz' : (⟨⟨c', hc'⟩, t'⟩ : Coord σ m0) = (⟨α' * genK0 b m0 + β', hcb'⟩, t') :=
    Prod.ext (Fin.ext hcα') rfl
  have hβ : β < genK0 b m0 := by rw [← hβdef]; exact Nat.mod_lt _ hK
  have hβ' : β' < genK0 b m0 := by rw [← hβ'def]; exact Nat.mod_lt _ hK
  have hkeyL : genStarKey b m0 r hb hK δ F (⟨c, hc⟩, t) =
      ⟨⟨β, hβ⟩, genStarLabel b m0 r β hb δ F α t⟩ := by
    simp only [genStarKey, α]
    cases hβdef
    rfl
  have hkeyR : genStarKey b m0 r hb hK δ F (⟨c', hc'⟩, t') =
      ⟨⟨β', hβ'⟩, genStarLabel b m0 r β' hb δ F α' t'⟩ := by
    simp only [genStarKey, α']
    cases hβ'def
    rfl
  rw [hkeyL, hkeyR, hz, hz']
  by_cases hββ : β = β'
  · subst hββ
    constructor
    · intro hlang
      have hl := (genstar_coordLang_eq_iff_label b m0 r hb2 hm0 hr δ F hδ0
        hmin.beh_injective hcb hcb' t t').1 hlang
      rw [hl]
    · intro hkey
      have h2 := (Sigma.mk.inj_iff.1 hkey).2
      exact (genstar_coordLang_eq_iff_label b m0 r hb2 hm0 hr δ F hδ0
        hmin.beh_injective hcb hcb' t t').2 (eq_of_heq h2)
  · constructor
    · intro hlang
      refine False.elim (sc_genstar_layers_ne b m0 r hb2 hm0 hr δ c0 F hδ0 hmin hne
        (⟨α * genK0 b m0 + β, hcb⟩, t) (⟨α' * genK0 b m0 + β', hcb'⟩, t') ?_ hlang)
      show (α * genK0 b m0 + β) % genK0 b m0 ≠ (α' * genK0 b m0 + β') % genK0 b m0
      rw [Nat.mul_comm α, Nat.mul_add_mod, Nat.mod_eq_of_lt hβ,
        Nat.mul_comm α', Nat.mul_add_mod, Nat.mod_eq_of_lt hβ']
      exact hββ
    · intro hkey
      exact False.elim (hββ (congrArg (fun x => x.1.val) hkey))

#print axioms genstar_block_runCoord
#print axioms sc_genstar_layers_ne
#print axioms genstar_coordLang_eq_iff_label
#print axioms genstar_coordLang_eq_iff_key

end PPSpec
