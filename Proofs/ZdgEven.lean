import Proofs.ZdgPIR
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Weak perfectness of zero-divisor graphs of `2 × 2` matrices

Let `R` be a finite commutative principal ideal ring all of whose local factors have even nilpotency
index. Then the chromatic number of the undirected zero-divisor graph of `M₂(R)` equals its clique
number. In particular `χ(Γ(M₂(ℤ/n²ℤ))) = n⁴ - 1`.

For a chain ring with `π ^ (2 * s) = 0` the matrices with all entries in `(π ^ s)` are coloured by
themselves. The other matrices are coloured with colours of the form `π ^ s • g`, `g` invertible.
For this, those of a given `π`-adic level form a blow-up of the graph of composable arcs on the
projective line over `R / π ^ (2 * (s - v))`.
-/

namespace ZdgEven

open Matrix Finset ZdgChain ZdgPIR
open scoped Classical

universe u

/-! ### Sperner families -/

theorem exists_sperner (n : ℕ) : ∃ k : ℕ, n ≤ Nat.choose k (k / 2) := by
  refine ⟨n + 1, ?_⟩
  have h := Nat.choose_le_middle 1 (n + 1)
  rw [Nat.choose_one_right] at h
  exact le_trans (Nat.le_succ n) h

/-- The least `k` with `n ≤ k.choose (k / 2)`. -/
noncomputable def sp (n : ℕ) : ℕ := Nat.find (exists_sperner n)

theorem sp_le_of {n k : ℕ} (h : n ≤ k.choose (k / 2)) : sp n ≤ k := Nat.find_min' _ h

theorem sp_le_self (n : ℕ) : sp n ≤ n := by
  refine sp_le_of ?_
  have h := Nat.choose_le_middle 1 n
  rwa [Nat.choose_one_right] at h

/-- Composable arcs can be coloured with `sp (card P)` colours. -/
theorem exists_arc_colour (P : Type*) [Fintype P] :
    ∃ d : ∀ a b : P, a ≠ b → Fin (sp (Fintype.card P)),
      ∀ a b c (h₁ : a ≠ b) (h₂ : b ≠ c), d a b h₁ ≠ d b c h₂ := by
  set k := sp (Fintype.card P) with hk
  have hs : Fintype.card P ≤ k.choose (k / 2) := Nat.find_spec (exists_sperner _)
  have : Nonempty (P ↪ (univ : Finset (Fin k)).powersetCard (k / 2)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact hs
  obtain ⟨S⟩ := this
  have pick : ∀ a b : P, a ≠ b → ∃ d, d ∈ (S a).1 ∧ d ∉ (S b).1 := by
    intro a b ne
    by_contra h
    push Not at h
    refine ne (S.injective (Subtype.ext (eq_of_subset_of_card_le h ?_)))
    rw [(mem_powersetCard.1 (S a).2).2, (mem_powersetCard.1 (S b).2).2]
  choose d d1 d2 using pick
  refine ⟨d, fun a b c h₁ h₂ e => ?_⟩
  exact d2 a b h₁ (e ▸ d1 b c h₂)

/-! ### Vectors and lines over a chain ring -/

variable {R : Type u} [CommRing R] [Fintype R] {π : R} {t q : ℕ}

/-- A unimodular vector of length two. -/
def Uni (u : Fin 2 → R) : Prop := ∃ i, IsUnit (u i)

/-- The orthogonal row vector. -/
def perp (w : Fin 2 → R) : Fin 2 → R := ![-w 1, w 0]

/-- The line spanned by `u` modulo `π ^ n`. -/
noncomputable def line (π : R) (n : ℕ) (u : Fin 2 → R) : Finset (Fin 2 → R) :=
  univ.filter fun z => ∃ a : R, ∀ i, π ^ n ∣ z i - a * u i

theorem mem_line {n : ℕ} {u z : Fin 2 → R} :
    z ∈ line π n u ↔ ∃ a : R, ∀ i, π ^ n ∣ z i - a * u i := by simp [line]

theorem Uni.perp {w : Fin 2 → R} (h : Uni w) : Uni (perp w) := by
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact ⟨1, by simpa [ZdgEven.perp] using hi⟩
  · exact ⟨0, by simpa [ZdgEven.perp] using hi⟩

theorem line_eq (h : Chain π t q) {n : ℕ} (hn : 1 ≤ n) {a b : Fin 2 → R} (ha : Uni a)
    (hab : ∃ c : R, ∀ i, π ^ n ∣ a i - c * b i) : line π n a = line π n b := by
  obtain ⟨c, hc⟩ := hab
  have uc : IsUnit c := by
    by_contra nu
    obtain ⟨i, hi⟩ := ha
    refine (h.nonunit (a i)).2 ?_ hi
    have h1 : π ∣ a i - c * b i := (dvd_pow_self π (by omega)).trans (hc i)
    have h2 : π ∣ c * b i := ((h.nonunit c).1 nu).mul_right _
    simpa using dvd_add h1 h2
  obtain ⟨d, hd⟩ := uc.exists_right_inv
  ext z
  rw [mem_line, mem_line]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e * c, fun i => ?_⟩
    have := dvd_add (he i) ((hc i).mul_left e)
    convert this using 1
    ring
  · rintro ⟨e, he⟩
    refine ⟨e * d, fun i => ?_⟩
    have := dvd_sub (he i) ((hc i).mul_left (e * d))
    convert this using 1
    linear_combination (-(e * b i)) * hd

theorem self_mem_line (n : ℕ) (u : Fin 2 → R) : u ∈ line π n u :=
  mem_line.2 ⟨1, fun i => by simp⟩

/-- All lines of unimodular vectors modulo `π ^ n`. -/
noncomputable def pts (π : R) (n : ℕ) : Finset (Finset (Fin 2 → R)) :=
  (univ.filter fun u : Fin 2 → R => Uni u).image (line π n)

theorem card_pts (h : Chain π t q) {n : ℕ} (hn : 1 ≤ n) (hnt : n ≤ t) :
    (pts π n).card ≤ q ^ n + q ^ (n - 1) := by
  have mem : ∀ (i : ℕ) (x : R), x ∈ dv (π ^ i) ↔ π ^ i ∣ x := fun i x => by simp [dv]
  have factor : ∀ (A : Finset R) (f : R → Finset (Fin 2 → R)),
      (∀ a ∈ A, ∀ b ∈ A, π ^ (t - n) * a = π ^ (t - n) * b → f a = f b) →
      (A.image f).card ≤ (A.image fun a => π ^ (t - n) * a).card := by
    intro A f hf
    set g : R → R := fun a => π ^ (t - n) * a with hg
    have : A.image f ⊆ (A.image g).image fun d =>
        if e : ∃ a ∈ A, g a = d then f e.choose else ∅ := by
      intro l hl
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
      refine mem_image.2 ⟨g a, mem_image_of_mem _ ha, ?_⟩
      have e : ∃ b ∈ A, g b = g a := ⟨a, ha, rfl⟩
      rw [dif_pos e]
      exact hf _ e.choose_spec.1 a ha e.choose_spec.2
    exact (card_le_card this).trans card_image_le
  have cong : ∀ a b : R, π ^ (t - n) * a = π ^ (t - n) * b → π ^ n ∣ a - b := by
    intro a b e
    have z : π ^ (t - n) * (a - b) = 0 := by rw [mul_sub, e, sub_self]
    have := (h.pow_mul_eq_zero (by omega) _).1 z
    rwa [show t - (t - n) = n by omega] at this
  set f1 : R → Finset (Fin 2 → R) := fun a => line π n ![1, a] with hf1
  set f2 : R → Finset (Fin 2 → R) := fun a => line π n ![a, 1] with hf2
  have sub : pts π n ⊆ univ.image f1 ∪ (dv π).image f2 := by
    intro l hl
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hl
    have hu := (mem_filter.1 hu).2
    rw [mem_union, mem_image, mem_image]
    by_cases h0 : IsUnit (u 0)
    · obtain ⟨d, hd⟩ := h0.exists_right_inv
      refine .inl ⟨u 1 * d, mem_univ _, (line_eq h hn hu ⟨u 0, fun i => ?_⟩).symm⟩
      have e : u i - u 0 * ![1, u 1 * d] i = 0 := by
        fin_cases i
        · simp
        · simp
          linear_combination (-(u 1)) * hd
      rw [e]
      exact dvd_zero _
    · have h1 : IsUnit (u 1) := by
        obtain ⟨i, hi⟩ := hu
        fin_cases i
        · exact absurd hi h0
        · exact hi
      obtain ⟨d, hd⟩ := h1.exists_right_inv
      refine .inr ⟨u 0 * d, ?_, (line_eq h hn hu ⟨u 1, fun i => ?_⟩).symm⟩
      · have : π ∣ u 0 * d := ((h.nonunit _).1 h0).mul_right _
        simpa [dv] using this
      have e : u i - u 1 * ![u 0 * d, 1] i = 0 := by
        fin_cases i
        · simp
          linear_combination (-(u 0)) * hd
        · simp
      rw [e]
      exact dvd_zero _
  have c1 : (univ.image f1).card ≤ q ^ n := by
    refine (factor univ f1 fun a _ b _ e => ?_).trans ?_
    · refine line_eq h hn ⟨0, by simp⟩ ⟨1, fun i => ?_⟩
      fin_cases i
      · simp
      · simpa using cong a b e
    · have : (univ.image fun a => π ^ (t - n) * a) ⊆ dv (π ^ (t - n)) := by
        intro d hd
        obtain ⟨a, -, rfl⟩ := mem_image.1 hd
        exact (mem _ _).2 (dvd_mul_right _ _)
      refine (card_le_card this).trans_eq ?_
      rw [h.card_dv (by omega)]
      congr 1
      omega
  have c2 : ((dv π).image f2).card ≤ q ^ (n - 1) := by
    refine (factor (dv π) f2 fun a _ b _ e => ?_).trans ?_
    · refine line_eq h hn ⟨1, by simp⟩ ⟨1, fun i => ?_⟩
      fin_cases i
      · simpa using cong a b e
      · simp
    · have : ((dv π).image fun a => π ^ (t - n) * a) ⊆ dv (π ^ (t - n + 1)) := by
        intro d hd
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
        refine (mem _ _).2 ?_
        rw [pow_succ]
        exact mul_dvd_mul_left _ (by simpa [dv] using ha)
      refine (card_le_card this).trans_eq ?_
      rw [h.card_dv (by omega)]
      congr 1
      omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add c1 c2))

/-! ### One level -/

/-- `x ≡ π ^ v u (perp w)ᵀ` modulo `π ^ (t - v)`. -/
def Rk (π : R) (t v : ℕ) (x : Matrix (Fin 2) (Fin 2) R) (u w : Fin 2 → R) : Prop :=
  Uni u ∧ Uni w ∧ ∀ i j, π ^ (t - v) ∣ x i j - π ^ v * u i * perp w j

/-- All entries are divisible by `π ^ v`. -/
def Dv (π : R) (v : ℕ) (x : Matrix (Fin 2) (Fin 2) R) : Prop := ∀ i j, π ^ v ∣ x i j

theorem Rk.unique (h : Chain π t q) {v : ℕ} (hv : 2 * v < t) {x : Matrix (Fin 2) (Fin 2) R}
    {u w u' w' : Fin 2 → R} (a : Rk π t v x u w) (b : Rk π t v x u' w') :
    line π (t - 2 * v) u = line π (t - 2 * v) u' ∧
      line π (t - 2 * v) w = line π (t - 2 * v) w' := by
  obtain ⟨hu, hw, e⟩ := a
  obtain ⟨hu', hw', e'⟩ := b
  have key : ∀ i j, π ^ (t - 2 * v) ∣ u i * perp w j - u' i * perp w' j := by
    intro i j
    have d := dvd_sub (e' i j) (e i j)
    have z : π ^ v * (π ^ v * (u i * perp w j - u' i * perp w' j)) = 0 := by
      obtain ⟨c, hc⟩ := d
      have : π ^ v * (u i * perp w j - u' i * perp w' j) = π ^ (t - v) * c := by
        rw [← hc]
        ring
      rw [this, ← mul_assoc, ← pow_add, show v + (t - v) = t by omega, h.pow, zero_mul]
    rw [← mul_assoc, ← pow_add] at z
    have := (h.pow_mul_eq_zero (by omega) _).1 z
    rwa [show t - (v + v) = t - 2 * v by omega] at this
  constructor
  · obtain ⟨j, hj⟩ := hw'.perp
    obtain ⟨d, hd⟩ := hj.exists_right_inv
    refine (line_eq h (by omega) hu' ⟨perp w j * d, fun i => ?_⟩).symm
    have := (dvd_neg.2 (key i j)).mul_right d
    convert this using 1
    linear_combination (-(u' i)) * hd
  · obtain ⟨i, hi⟩ := hu'
    obtain ⟨d, hd⟩ := hi.exists_right_inv
    refine (line_eq h (by omega) hw' ⟨u i * d, fun j => ?_⟩).symm
    have k0 := (dvd_neg.2 (key i 1)).mul_right d
    have k1 := (key i 0).mul_right d
    fin_cases j
    · have e0 : w' 0 - u i * d * w 0 = -(u i * perp w 1 - u' i * perp w' 1) * d := by
        simp [perp]
        linear_combination (-(w' 0)) * hd
      change π ^ (t - 2 * v) ∣ w' 0 - u i * d * w 0
      rw [e0]
      exact k0
    · have e1 : w' 1 - u i * d * w 1 = (u i * perp w 0 - u' i * perp w' 0) * d := by
        simp [perp]
        linear_combination (-(w' 1)) * hd
      change π ^ (t - 2 * v) ∣ w' 1 - u i * d * w 1
      rw [e1]
      exact k1

/-- A row orthogonal to a unimodular vector is a multiple of its orthogonal row. -/
theorem row_eq {n : ℕ} {u r : Fin 2 → R} (hu : Uni u) (z : π ^ n ∣ r 0 * u 0 + r 1 * u 1) :
    ∃ a : R, ∀ j, π ^ n ∣ r j - a * perp u j := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨d, hd⟩ := hi.exists_right_inv
  fin_cases i
  · change u 0 * d = 1 at hd
    refine ⟨r 1 * d, fun j => ?_⟩
    fin_cases j
    · have e : r 0 - r 1 * d * -u 1 = (r 0 * u 0 + r 1 * u 1) * d := by
        linear_combination (-(r 0)) * hd
      change π ^ n ∣ r 0 - r 1 * d * -u 1
      rw [e]
      exact z.mul_right _
    · have e : r 1 - r 1 * d * u 0 = 0 := by linear_combination (-(r 1)) * hd
      change π ^ n ∣ r 1 - r 1 * d * u 0
      rw [e]
      exact dvd_zero _
  · change u 1 * d = 1 at hd
    refine ⟨-(r 0) * d, fun j => ?_⟩
    fin_cases j
    · have e : r 0 - -(r 0) * d * -u 1 = 0 := by linear_combination (-(r 0)) * hd
      change π ^ n ∣ r 0 - -(r 0) * d * -u 1
      rw [e]
      exact dvd_zero _
    · have e : r 1 - -(r 0) * d * u 0 = (r 0 * u 0 + r 1 * u 1) * d := by
        linear_combination (-(r 1)) * hd
      change π ^ n ∣ r 1 - -(r 0) * d * u 0
      rw [e]
      exact z.mul_right _

/-- A matrix of exact level `v` is `π ^ v` times a matrix with a unit entry. -/
theorem exists_prim {v : ℕ} (h : Chain π t q) {x : Matrix (Fin 2) (Fin 2) R} (hx : Dv π v x)
    (nx : ¬Dv π (v + 1) x) :
    ∃ y : Matrix (Fin 2) (Fin 2) R, (∀ i j, x i j = π ^ v * y i j) ∧ ∃ i j, IsUnit (y i j) := by
  choose y hy using hx
  refine ⟨Matrix.of y, hy, ?_⟩
  by_contra c
  refine nx fun i j => ?_
  have : π ∣ y i j := (h.nonunit _).1 fun hu => c ⟨i, j, hu⟩
  rw [hy i j, pow_succ]
  exact mul_dvd_mul_left _ this

/-- If two matrices of the same level have product zero then both have rank one modulo the
complementary precision, and the head of the second is the tail of the first. -/
theorem of_mul_eq_zero (h : Chain π t q) {v : ℕ} (hv : 2 * v < t)
    {x y : Matrix (Fin 2) (Fin 2) R} (hx : Dv π v x) (nx : ¬Dv π (v + 1) x) (hy : Dv π v y)
    (ny : ¬Dv π (v + 1) y) (z : x * y = 0) :
    ∃ a w b w' : Fin 2 → R, Rk π t v x a w ∧ Rk π t v y b w' ∧
      line π (t - 2 * v) b = line π (t - 2 * v) w := by
  obtain ⟨x1, ex, ix, jx, ux⟩ := exists_prim h hx nx
  obtain ⟨y1, ey, iy, jy, uy⟩ := exists_prim h hy ny
  set n := t - 2 * v with hn
  have n1 : 1 ≤ n := by omega
  have red : ∀ i j, π ^ n ∣ x1 i 0 * y1 0 j + x1 i 1 * y1 1 j := by
    intro i j
    have e := congrFun (congrFun z i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, ex, ex, ey, ey] at e
    have e' : π ^ (v + v) * (x1 i 0 * y1 0 j + x1 i 1 * y1 1 j) = 0 := by
      rw [pow_add]
      linear_combination e
    have := (h.pow_mul_eq_zero (by omega) _).1 e'
    rwa [show t - (v + v) = n by omega] at this
  set c : Fin 2 → R := fun k => y1 k jy with hc
  set r : Fin 2 → R := fun l => x1 ix l with hr
  have uc : Uni c := ⟨iy, uy⟩
  have ur : Uni r := ⟨jx, ux⟩
  choose a ha using fun i => row_eq (r := fun l => x1 i l) uc (red i jy)
  choose b hb using fun j => row_eq (π := π) (n := n) (r := fun k => y1 k j) ur
    (by
      have := red ix j
      simp only [hr]
      convert this using 1
      ring)
  have ua : Uni a := by
    refine ⟨ix, ?_⟩
    by_contra nu
    refine (h.nonunit (x1 ix jx)).2 ?_ ux
    have h1 := (dvd_pow_self π (by omega : n ≠ 0)).trans (ha ix jx)
    have h2 : π ∣ a ix * perp c jx := ((h.nonunit _).1 nu).mul_right _
    simpa using dvd_add h1 h2
  have ub : Uni b := by
    refine ⟨jy, ?_⟩
    by_contra nu
    refine (h.nonunit (y1 iy jy)).2 ?_ uy
    have h1 := (dvd_pow_self π (by omega : n ≠ 0)).trans (hb jy iy)
    have h2 : π ∣ b jy * perp r iy := ((h.nonunit _).1 nu).mul_right _
    simpa using dvd_add h1 h2
  have up : ∀ s : R, π ^ n ∣ s → π ^ (t - v) ∣ π ^ v * s := by
    intro s hs
    rw [show t - v = v + n by omega, pow_add]
    exact mul_dvd_mul_left _ hs
  set w' : Fin 2 → R := ![b 1, -b 0] with hw'
  have pw' : perp w' = b := by
    funext j
    fin_cases j <;> simp [perp, hw']
  have uw' : Uni w' := by
    obtain ⟨i, hi⟩ := ub
    fin_cases i
    · exact ⟨1, by simpa [hw'] using hi⟩
    · exact ⟨0, by simpa [hw'] using hi⟩
  refine ⟨a, c, perp r, w', ⟨ua, uc, fun i j => ?_⟩, ⟨ur.perp, uw', fun i j => ?_⟩, ?_⟩
  · have := up _ (ha i j)
    rw [ex]
    convert this using 1
    ring
  · have := up _ (hb j i)
    rw [ey, pw']
    convert this using 1
    ring
  · refine (line_eq h n1 uc ⟨b jy, fun k => hb jy k⟩).symm

/-- The matrices of level `v` which are loops at the line `p`. -/
noncomputable def loops (π : R) (t v : ℕ) (p : Finset (Fin 2 → R)) :
    Finset (Matrix (Fin 2) (Fin 2) R) :=
  univ.filter fun x => ∃ u w, Rk π t v x u w ∧ line π (t - 2 * v) u = p ∧ line π (t - 2 * v) w = p

theorem card_loops (h : Chain π t q) {v : ℕ} (hv : 2 * v < t) (p : Finset (Fin 2 → R)) :
    (loops π t v p).card ≤ (q ^ (t - 2 * v) - q ^ (t - 2 * v - 1)) * q ^ (4 * v) := by
  rcases (loops π t v p).eq_empty_or_nonempty with e | ⟨x0, hx0⟩
  · rw [e]
    simp
  obtain ⟨u0, w0, r0, hu0, -⟩ := (mem_filter.1 hx0).2
  set n := t - 2 * v with hn
  have n1 : 1 ≤ n := by omega
  have mem : ∀ (i : ℕ) (x : R), x ∈ dv (π ^ i) ↔ π ^ i ∣ x := fun i x => by simp [dv]
  set U : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => u0 i * perp u0 j with hU
  set A := dv (π ^ (2 * v)) \ dv (π ^ (2 * v + 1)) with hA
  set B := ZdgChain.boxM fun _ _ : Fin 2 => dv (π ^ (t - v)) with hB
  set rep : R → R := fun d => if e : ∃ c, π ^ (2 * v) * c = d then e.choose else 0 with hrep
  have sub : loops π t v p ⊆ (A ×ˢ B).image fun z => (π ^ v * rep z.1) • U + z.2 := by
    intro x hx
    obtain ⟨u, w, ⟨hu, hw, e⟩, lu, lw⟩ := (mem_filter.1 hx).2
    have gen : ∀ y : Fin 2 → R, Uni y → line π n y = p →
        ∃ a : R, IsUnit a ∧ ∀ i, π ^ n ∣ y i - a * u0 i := by
      intro y hy ly
      have : y ∈ line π n u0 := by
        rw [hu0, ← ly]
        exact self_mem_line _ _
      obtain ⟨a, ha⟩ := mem_line.1 this
      refine ⟨a, ?_, ha⟩
      by_contra nu
      obtain ⟨i, hi⟩ := hy
      refine (h.nonunit (y i)).2 ?_ hi
      have h1 := (dvd_pow_self π (by omega : n ≠ 0)).trans (ha i)
      have h2 : π ∣ a * u0 i := ((h.nonunit _).1 nu).mul_right _
      simpa using dvd_add h1 h2
    obtain ⟨a, ua, ha⟩ := gen u hu lu
    obtain ⟨b, ub, hb⟩ := gen w hw lw
    set c := a * b with hc
    have uc : IsUnit c := ua.mul ub
    have pb : ∀ j, π ^ n ∣ perp w j - b * perp u0 j := by
      intro j
      fin_cases j
      · have := dvd_neg.2 (hb 1)
        simp [perp]
        convert this using 1
        ring
      · simpa [perp] using hb 0
    have near : ∀ i j, π ^ (t - v) ∣ x i j - π ^ v * c * U i j := by
      intro i j
      have p1 : π ^ n ∣ u i * perp w j - c * (u0 i * perp u0 j) := by
        have := dvd_add ((ha i).mul_right (perp w j)) ((pb j).mul_left (a * u0 i))
        convert this using 1
        rw [hc]
        ring
      have p2 : π ^ (t - v) ∣ π ^ v * (u i * perp w j - c * (u0 i * perp u0 j)) := by
        rw [show t - v = v + n by omega, pow_add]
        exact mul_dvd_mul_left _ p1
      have := dvd_add (e i j) p2
      convert this using 1
      rw [hU, Matrix.of_apply]
      ring
    have hd : π ^ (2 * v) * c ∈ A := by
      refine mem_sdiff.2 ⟨(mem _ _).2 (dvd_mul_right _ _), fun k => ?_⟩
      obtain ⟨d, hd⟩ := (mem _ _).1 k
      obtain ⟨ci, hci⟩ := uc.exists_right_inv
      have z : π ^ (2 * v) * (1 - π * (d * ci)) = 0 := by
        rw [pow_succ] at hd
        linear_combination ci * hd - π ^ (2 * v) * hci
      have := (h.pow_mul_eq_zero (by omega) _).1 z
      have one : π ∣ (1 : R) := by
        have h1 := (dvd_pow_self π (by omega : t - 2 * v ≠ 0)).trans this
        have h2 : π ∣ π * (d * ci) := dvd_mul_right _ _
        simpa using dvd_add h1 h2
      exact (h.nonunit π).2 dvd_rfl (isUnit_of_dvd_one one)
    have ex : ∃ c', π ^ (2 * v) * c' = π ^ (2 * v) * c := ⟨c, rfl⟩
    have rc : π ^ (t - v) ∣ π ^ v * (c - rep (π ^ (2 * v) * c)) := by
      have er : rep (π ^ (2 * v) * c) = ex.choose := dif_pos ex
      have z : π ^ (2 * v) * (c - rep (π ^ (2 * v) * c)) = 0 := by
        rw [er, mul_sub, ex.choose_spec, sub_self]
      have := (h.pow_mul_eq_zero (by omega) _).1 z
      rw [show t - v = v + n by omega, pow_add]
      exact mul_dvd_mul_left _ this
    refine mem_image.2 ⟨(π ^ (2 * v) * c, x - (π ^ v * rep (π ^ (2 * v) * c)) • U),
      mem_product.2 ⟨hd, ZdgChain.mem_boxM.2 fun i j => (mem _ _).2 ?_⟩,
      add_sub_cancel _ _⟩
    have := dvd_add (near i j) (rc.mul_right (U i j))
    dsimp only
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    convert this using 1
    ring
  have cA : A.card = q ^ n - q ^ (n - 1) := by
    have s : dv (π ^ (2 * v + 1)) ⊆ dv (π ^ (2 * v)) := fun y hy =>
      (mem _ _).2 ((pow_dvd_pow π (Nat.le_succ _)).trans ((mem _ _).1 hy))
    rw [hA, card_sdiff_of_subset s, h.card_dv (show 2 * v ≤ t by omega),
      h.card_dv (show 2 * v + 1 ≤ t by omega), show t - (2 * v + 1) = n - 1 by omega]
  have cB : B.card = q ^ (4 * v) := by
    rw [hB, ZdgChain.card_boxM, h.card_dv (show t - v ≤ t by omega),
      show t - (t - v) = v by omega, ← pow_add, ← pow_add]
    congr 1
    omega
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product, cA, cB]

/-- The matrices of level `v` can be coloured with few colours. -/
theorem level_colour (h : Chain π t q) {v : ℕ} (hv : 2 * v < t) {N : ℕ}
    (hN : (q ^ (t - 2 * v) - q ^ (t - 2 * v - 1)) * q ^ (4 * v) + sp (pts π (t - 2 * v)).card
      ≤ N) (N0 : 0 < N) :
    ∃ col : Matrix (Fin 2) (Fin 2) R → Fin N, ∀ x y, Dv π v x → ¬Dv π (v + 1) x → Dv π v y →
      ¬Dv π (v + 1) y → x ≠ y → x * y = 0 → col x ≠ col y := by
  set n := t - 2 * v with hn
  set L := (q ^ n - q ^ (n - 1)) * q ^ (4 * v) with hL
  set K := sp (pts π n).card with hK
  obtain ⟨d, hd⟩ : ∃ d : ∀ a b : pts π n, a ≠ b → Fin K,
      ∀ a b c (h₁ : a ≠ b) (h₂ : b ≠ c), d a b h₁ ≠ d b c h₂ := by
    have := exists_arc_colour (pts π n)
    rwa [Fintype.card_coe] at this
  have emb : ∀ p : Finset (Fin 2 → R), Nonempty (loops π t v p ↪ Fin L) := fun p => by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_coe, Fintype.card_fin]
    exact card_loops h hv p
  have em := fun p => Classical.choice (emb p)
  have pm : ∀ u : Fin 2 → R, Uni u → line π n u ∈ pts π n := fun u hu =>
    mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hu⟩)
  let P : Matrix (Fin 2) (Fin 2) R → Prop := fun x => ∃ z : (Fin 2 → R) × (Fin 2 → R),
    Rk π t v x z.1 z.2
  let hd' : ∀ x, P x → pts π n := fun x e =>
    ⟨line π n e.choose.1, pm _ e.choose_spec.1⟩
  let tl : ∀ x, P x → pts π n := fun x e =>
    ⟨line π n e.choose.2, pm _ e.choose_spec.2.1⟩
  have inL : ∀ x (e : P x), tl x e = hd' x e → x ∈ loops π t v (hd' x e).1 := fun x e c =>
    mem_filter.2 ⟨mem_univ _, e.choose.1, e.choose.2, e.choose_spec, rfl,
      congrArg Subtype.val c⟩
  let col0 : Matrix (Fin 2) (Fin 2) R → Fin L ⊕ Fin K ⊕ Unit := fun x =>
    if e : P x then
      if c : tl x e = hd' x e then .inl (em _ ⟨x, inL x e c⟩) else .inr (.inl (d _ _ c))
    else .inr (.inr ())
  have val : ∀ x u w, Rk π t v x u w → ∃ e : P x, (hd' x e).1 = line π n u ∧
      (tl x e).1 = line π n w := by
    intro x u w r
    have e : P x := ⟨(u, w), r⟩
    exact ⟨e, (Rk.unique h hv e.choose_spec r).1, (Rk.unique h hv e.choose_spec r).2⟩
  have emc : ∀ (p p' : Finset (Fin 2 → R)) (x y) (hx : x ∈ loops π t v p)
      (hy : y ∈ loops π t v p'), p = p' → em p ⟨x, hx⟩ = em p' ⟨y, hy⟩ → x = y := by
    intro p p' x y hx hy e c
    subst e
    exact congrArg Subtype.val ((em p).injective c)
  have main : ∀ x y, Dv π v x → ¬Dv π (v + 1) x → Dv π v y → ¬Dv π (v + 1) y → x ≠ y →
      x * y = 0 → col0 x ≠ col0 y ∧ col0 x ≠ .inr (.inr ()) ∧ col0 y ≠ .inr (.inr ()) := by
    intro x y hx nx hy ny ne z
    obtain ⟨a, w, b, w', rx, ry, l⟩ := of_mul_eq_zero h hv hx nx hy ny z
    obtain ⟨ex, -, tx⟩ := val x a w rx
    obtain ⟨ey, hey, -⟩ := val y b w' ry
    have link : tl x ex = hd' y ey := Subtype.ext (by rw [tx, hey, l])
    have nu : ∀ z (e : P z), col0 z ≠ .inr (.inr ()) := by
      intro z e
      simp only [col0, dif_pos e]
      split_ifs <;> simp
    refine ⟨?_, nu x ex, nu y ey⟩
    simp only [col0, dif_pos ex, dif_pos ey]
    by_cases cx : tl x ex = hd' x ex <;> by_cases cy : tl y ey = hd' y ey
    · rw [dif_pos cx, dif_pos cy]
      intro c
      refine ne (emc _ _ x y (inL x ex cx) (inL y ey cy) ?_ (Sum.inl.inj c))
      rw [← link, cx]
    · rw [dif_pos cx, dif_neg cy]
      simp
    · rw [dif_neg cx, dif_pos cy]
      simp
    · rw [dif_neg cx, dif_neg cy]
      intro c
      have c := Sum.inl.inj (Sum.inr.inj c)
      have ne1 : hd' y ey ≠ hd' x ex := link ▸ cx
      have ne2 : tl y ey ≠ hd' y ey := cy
      refine hd (tl y ey) (hd' y ey) (hd' x ex) ne2 ne1 ?_
      rw [← c]
      congr 1
  have card : Fintype.card (Fin L ⊕ Fin K) ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact hN
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  let g : Fin L ⊕ Fin K ⊕ Unit → Fin N := fun c =>
    match c with
    | .inl a => f (.inl a)
    | .inr (.inl b) => f (.inr b)
    | .inr (.inr _) => ⟨0, N0⟩
  refine ⟨fun x => g (col0 x), fun x y hx nx hy ny ne z c => ?_⟩
  obtain ⟨m1, m2, m3⟩ := main x y hx nx hy ny ne z
  refine m1 ?_
  change g (col0 x) = g (col0 y) at c
  rcases ex : col0 x with a | a | a <;> rcases ey : col0 y with b | b | b <;>
    rw [ex, ey] at c <;> simp only [g] at c
  · rw [Sum.inl.inj (f.injective c)]
  · exact absurd (f.injective c) (by simp)
  · exact absurd ey m3
  · exact absurd (f.injective c) (by simp)
  · rw [Sum.inr.inj (f.injective c)]
  · exact absurd ey m3
  · exact absurd ex m2
  · exact absurd ex m2

/-! ### The count -/

theorem count {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (P : ℕ → ℕ)
    (hP : ∀ v < s, P v ≤ q ^ (2 * s - 2 * v) + q ^ (2 * s - 2 * v - 1)) :
    ∑ v ∈ range s, ((q ^ (2 * s - 2 * v) - q ^ (2 * s - 2 * v - 1)) * q ^ (4 * v) + sp (P v))
      ≤ (q ^ 2 - 1) * (q ^ 2 - q) * q ^ (4 * (s - 1)) := by
  have q2 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have q4 : 4 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  rcases eq_or_lt_of_le hs with rfl | s2
  · have hP0 := hP 0 (by omega)
    simp only [sum_range_one, mul_one, mul_zero, Nat.sub_zero, pow_zero, Nat.sub_self] at hP0 ⊢
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hP0 ⊢
    rcases eq_or_lt_of_le hq with rfl | q3
    · have : sp (P 0) ≤ 4 := sp_le_of (le_trans hP0 (by decide))
      norm_num
      omega
    · have a := sp_le_self (P 0)
      have b : 8 ≤ q ^ 2 - 1 := by
        have : 3 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left q3 2
        omega
      have c := Nat.mul_le_mul_right (q ^ 2 - q) b
      have d : 3 * q ≤ q ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right q q3
      omega
  set Q := ∑ v ∈ range s, q ^ (2 * v) with hQ
  have geo : ∀ k, 3 * ∑ v ∈ range k, q ^ (2 * v) ≤ q ^ (2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k IH =>
      rw [sum_range_succ, mul_add, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      have := Nat.mul_le_mul_left (q ^ (2 * k)) q4
      omega
  have flip : ∑ v ∈ range s, q ^ (2 * s - 2 * v - 1) = q * Q := by
    rw [hQ, mul_sum, ← sum_range_reflect (fun v => q * q ^ (2 * v)) s]
    refine sum_congr rfl fun v hv => ?_
    have := mem_range.1 hv
    rw [← pow_succ']
    congr 1
    omega
  have term : ∀ v ∈ range s,
      (q ^ (2 * s - 2 * v) - q ^ (2 * s - 2 * v - 1)) * q ^ (4 * v) + sp (P v)
        ≤ (q - 1) * q ^ (2 * s - 1) * q ^ (2 * v) + (q + 1) * q ^ (2 * s - 2 * v - 1) := by
    intro v hv
    have hv := mem_range.1 hv
    have e : q ^ (2 * s - 2 * v) = q * q ^ (2 * s - 2 * v - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    refine Nat.add_le_add (le_of_eq ?_) ((sp_le_self _).trans ((hP v hv).trans_eq ?_))
    · rw [e, show q * q ^ (2 * s - 2 * v - 1) - q ^ (2 * s - 2 * v - 1)
        = (q - 1) * q ^ (2 * s - 2 * v - 1) by rw [Nat.sub_mul, one_mul], mul_assoc, mul_assoc,
        ← pow_add, ← pow_add]
      congr 2
      omega
    · rw [e, add_mul, one_mul]
  have sum := (sum_le_sum term).trans_eq
    (show _ = (q - 1) * q ^ (2 * s - 1) * Q + (q + 1) * (q * Q) by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, flip, ← hQ])
  have big : (q + 1) * q ≤ q ^ (2 * s - 1) := by
    have a : q ^ 3 ≤ q ^ (2 * s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have b : (q + 1) * q ≤ q ^ 2 * q := Nat.mul_le_mul_right q (by
      have := Nat.mul_le_mul_right q hq
      rw [← sq] at this
      omega)
    rw [← pow_succ] at b
    exact b.trans a
  have one : (q - 1) * q ^ (2 * s - 1) * Q + (q + 1) * (q * Q) ≤ q ^ (2 * s) * Q := by
    rw [← mul_assoc (q + 1), ← add_mul]
    refine Nat.mul_le_mul_right Q ?_
    have e : q ^ (2 * s) = q * q ^ (2 * s - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have f : (q - 1) * q ^ (2 * s - 1) + q ^ (2 * s - 1) = q * q ^ (2 * s - 1) := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega
  have three : 3 * (q ^ (2 * s) * Q) ≤ q ^ (4 * s) := by
    rw [show 4 * s = 2 * s + 2 * s by ring, pow_add, mul_left_comm]
    exact Nat.mul_le_mul_left _ (geo s)
  have gl : q ^ 4 ≤ 3 * ((q ^ 2 - 1) * (q ^ 2 - q)) := by
    have a : 3 * q ^ 2 ≤ 4 * (q ^ 2 - 1) := by omega
    have b : q ^ 2 ≤ 2 * (q ^ 2 - q) := by
      have := Nat.mul_le_mul_right q hq
      rw [← sq] at this
      omega
    have c := Nat.mul_le_mul a b
    have e : 3 * q ^ 2 * q ^ 2 = 3 * q ^ 4 := by ring
    have f : 4 * (q ^ 2 - 1) * (2 * (q ^ 2 - q)) = 8 * ((q ^ 2 - 1) * (q ^ 2 - q)) := by ring
    omega
  have last : q ^ (4 * s) ≤ 3 * ((q ^ 2 - 1) * (q ^ 2 - q) * q ^ (4 * (s - 1))) := by
    rw [show 4 * s = 4 + 4 * (s - 1) by omega, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ gl
  omega

/-! ### One chain ring -/

variable [DecidableEq R]

/-- Enough colours of the form `π ^ s • g` with `g` invertible. -/
theorem card_safe (h : Chain π t q) {s : ℕ} (hs : 1 ≤ s) (ht : t = 2 * s) :
    (q ^ 2 - 1) * (q ^ 2 - q) * q ^ (4 * (s - 1))
      ≤ ((ZdgChain.boxM fun _ _ : Fin 2 => dv (π ^ s)).filter fun y =>
          ∃ M : (Matrix (Fin 2) (Fin 2) R)ˣ, y = π ^ s • (M : Matrix (Fin 2) (Fin 2) R)).card := by
  have mem : ∀ (i : ℕ) (x : R), x ∈ dv (π ^ i) ↔ π ^ i ∣ x := fun i x => by simp [dv]
  have hq := h.two_le
  set I : Ideal R := Ideal.span {π} with hI
  have memI : ∀ x : R, Ideal.Quotient.mk I x = 0 ↔ π ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton]
  have : Fintype (R ⧸ I) := Fintype.ofFinite _
  have nt : Nontrivial (R ⧸ I) := by
    refine ⟨1, 0, fun c => ?_⟩
    rw [← map_one (Ideal.Quotient.mk I), memI] at c
    exact (h.nonunit π).2 dvd_rfl (isUnit_of_dvd_one c)
  have hF : IsField (R ⧸ I) := ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ux : IsUnit x := by
      by_contra c
      exact ha ((memI x).2 ((h.nonunit x).1 c))
    obtain ⟨y, hy⟩ := ux.exists_right_inv
    exact ⟨Ideal.Quotient.mk I y, by rw [← map_mul, hy, map_one]⟩⟩
  let _ : Field (R ⧸ I) := hF.toField
  have cF : Fintype.card (R ⧸ I) = q := by
    have e := Submodule.card_eq_card_quotient_mul_card I
    have cI : Nat.card I = q ^ (t - 1) := by
      rw [← h.card_dv_self, ← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      simp [dv, hI, Ideal.mem_span_singleton]
    rw [h.card, cI, Nat.card_eq_fintype_card] at e
    have e' : q ^ (t - 1) * q = q ^ (t - 1) * Fintype.card (R ⧸ I) := by
      rw [← pow_succ, show t - 1 + 1 = t by omega]
      exact e
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) e').symm
  set σ : R ⧸ I → R := Function.surjInv Ideal.Quotient.mk_surjective with hσ
  have mkσ : ∀ a, Ideal.Quotient.mk I (σ a) = a :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  set W := ZdgChain.boxM fun _ _ : Fin 2 => dv (π ^ (s + 1)) with hW
  have cW : W.card = q ^ (4 * (s - 1)) := by
    rw [hW, ZdgChain.card_boxM, h.card_dv (show s + 1 ≤ t by omega),
      show t - (s + 1) = s - 1 by omega, ← pow_add, ← pow_add]
    congr 1
    omega
  set f : GL (Fin 2) (R ⧸ I) × W → Matrix (Fin 2) (Fin 2) R := fun z =>
    π ^ s • (z.1 : Matrix (Fin 2) (Fin 2) (R ⧸ I)).map σ + z.2.1 with hf
  have fmem : ∀ z, f z ∈ (ZdgChain.boxM fun _ _ : Fin 2 => dv (π ^ s)).filter fun y =>
      ∃ M : (Matrix (Fin 2) (Fin 2) R)ˣ, y = π ^ s • (M : Matrix (Fin 2) (Fin 2) R) := by
    rintro ⟨g, w, hw⟩
    have hw' : ∀ i j, ∃ c, w i j = π ^ (s + 1) * c := fun i j =>
      (mem _ _).1 (ZdgChain.mem_boxM.1 hw i j)
    choose c hc using hw'
    set M : Matrix (Fin 2) (Fin 2) R :=
      (g : Matrix (Fin 2) (Fin 2) (R ⧸ I)).map σ + π • Matrix.of c with hM
    have eM : f (g, ⟨w, hw⟩) = π ^ s • M := by
      ext i j
      simp only [hf, hM, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hc,
        pow_succ]
      ring
    have uM : IsUnit M := by
      rw [Matrix.isUnit_iff_isUnit_det]
      by_contra nu
      have d0 := (memI _).2 ((h.nonunit _).1 nu)
      have mm : (Ideal.Quotient.mk I).mapMatrix M = (g : Matrix (Fin 2) (Fin 2) (R ⧸ I)) := by
        ext i j
        simp [hM, mkσ, (memI π).2 dvd_rfl]
      rw [RingHom.map_det, mm] at d0
      exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero d0
    refine mem_filter.2 ⟨ZdgChain.mem_boxM.2 fun i j => (mem _ _).2 ?_, uM.unit, eM⟩
    rw [eM, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  have finj : Function.Injective f := by
    rintro ⟨g, w, hw⟩ ⟨g', w', hw'⟩ e
    have eg : g = g' := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      have e1 := congrFun (congrFun e i) j
      simp only [hf, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at e1
      obtain ⟨c, hc⟩ := (mem _ _).1 (ZdgChain.mem_boxM.1 hw i j)
      obtain ⟨c', hc'⟩ := (mem _ _).1 (ZdgChain.mem_boxM.1 hw' i j)
      rw [hc, hc', pow_succ] at e1
      have z : π ^ s * (σ (g.1 i j) - σ (g'.1 i j) - π * (c' - c)) = 0 := by
        linear_combination e1
      have d := (h.pow_mul_eq_zero (by omega) _).1 z
      have d1 : π ∣ σ (g.1 i j) - σ (g'.1 i j) - π * (c' - c) :=
        (dvd_pow_self π (by omega : t - s ≠ 0)).trans d
      have d2 : π ∣ σ (g.1 i j) - σ (g'.1 i j) := by
        simpa using dvd_add d1 (dvd_mul_right π (c' - c))
      have := (memI _).2 d2
      rwa [map_sub, mkσ, mkσ, sub_eq_zero] at this
    subst eg
    have : w = w' := add_left_cancel e
    subst this
    rfl
  have := card_le_card_of_injOn f (s := univ) (fun z _ => fmem z) finj.injOn
  rw [card_univ, Fintype.card_prod, Fintype.card_coe, cW, ← Nat.card_eq_fintype_card,
    Matrix.card_GL_field, Fin.prod_univ_two] at this
  simpa [cF] using this

/-- `M₂(R)`, with `0` and the units, has a colouring with `q ^ (4 * s)` colours. -/
theorem colour_chain (h : Chain π t q) {s : ℕ} (hs : 1 ≤ s) (ht : t = 2 * s) :
    ∃ col : Matrix (Fin 2) (Fin 2) R → Fin (q ^ (4 * s)), ∀ x y, x ≠ y →
      x * y = 0 ∨ y * x = 0 → col x ≠ col y := by
  have mem : ∀ (i : ℕ) (x : R), x ∈ dv (π ^ i) ↔ π ^ i ∣ x := fun i x => by simp [dv]
  have hq := h.two_le
  set B := ZdgChain.boxM fun _ _ : Fin 2 => dv (π ^ s) with hB
  have mB : ∀ x : Matrix (Fin 2) (Fin 2) R, x ∈ B ↔ Dv π s x := fun x => by
    rw [hB, ZdgChain.mem_boxM]
    simp only [mem, Dv]
  have cB : B.card = q ^ (4 * s) := by
    rw [hB, ZdgChain.card_boxM, h.card_dv (show s ≤ t by omega), show t - s = s by omega,
      ← pow_add, ← pow_add]
    congr 1
    omega
  set G := B.filter fun y =>
    ∃ M : (Matrix (Fin 2) (Fin 2) R)ˣ, y = π ^ s • (M : Matrix (Fin 2) (Fin 2) R) with hG
  set N : ℕ → ℕ := fun v =>
    (q ^ (t - 2 * v) - q ^ (t - 2 * v - 1)) * q ^ (4 * v) + sp (pts π (t - 2 * v)).card with hN
  have total : ∑ v ∈ range s, N v ≤ G.card := by
    refine le_trans ?_ (card_safe h hs ht)
    have := count hq hs (fun v => (pts π (t - 2 * v)).card) fun v hv => by
      rw [← ht]
      exact card_pts h (by omega) (by omega)
    simpa only [hN, ← ht] using this
  have Npos : ∀ v < s, 0 < N v := by
    intro v hv
    have a : q ^ (t - 2 * v - 1) < q ^ (t - 2 * v) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have b : 0 < q ^ (4 * v) := Nat.pow_pos (by omega)
    have := Nat.mul_pos (Nat.sub_pos_of_lt a) b
    simp only [hN]
    omega
  have lv : ∀ v : Fin s, ∃ col : Matrix (Fin 2) (Fin 2) R → Fin (N v), ∀ x y, Dv π v x →
      ¬Dv π (v + 1) x → Dv π v y → ¬Dv π (v + 1) y → x ≠ y → x * y = 0 → col x ≠ col y :=
    fun v => level_colour h (by omega) le_rfl (Npos v v.2)
  choose col hcol using lv
  have card : Fintype.card (Σ v : Fin s, Fin (N v)) ≤ Fintype.card G := by
    rw [Fintype.card_sigma, Fintype.card_coe]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range N]
    exact total
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  set lvl : Matrix (Fin 2) (Fin 2) R → ℕ := fun x => Nat.findGreatest (fun v => Dv π v x) s
    with hlvl
  have spec : ∀ x, x ∉ B → lvl x < s ∧ Dv π (lvl x) x ∧ ¬Dv π (lvl x + 1) x := by
    intro x hx
    have d0 : Dv π 0 x := fun i j => by simp
    have d : Dv π (lvl x) x := Nat.findGreatest_spec (P := fun v => Dv π v x) (Nat.zero_le s) d0
    have lt : lvl x < s := by
      refine lt_of_le_of_ne (Nat.findGreatest_le _) fun e => hx ((mB x).2 ?_)
      rw [← e]
      exact d
    exact ⟨lt, d, Nat.findGreatest_is_greatest (P := fun v => Dv π v x) (Nat.lt_succ_self _) lt⟩
  let c : Matrix (Fin 2) (Fin 2) R → B := fun x =>
    if hx : x ∈ B then ⟨x, hx⟩ else
      ⟨(f ⟨⟨lvl x, (spec x hx).1⟩, col _ x⟩).1,
        (mem_filter.1 (f ⟨⟨lvl x, (spec x hx).1⟩, col _ x⟩).2).1⟩
  have safe : ∀ (y : G) (x : Matrix (Fin 2) (Fin 2) R), x ∉ B → x * y.1 ≠ 0 ∧ y.1 * x ≠ 0 := by
    rintro ⟨y, hy⟩ x hx
    obtain ⟨-, M, rfl⟩ := mem_filter.1 hy
    have back : π ^ s • x = 0 → False := fun z => by
      refine hx ((mB x).2 fun i j => ?_)
      have e := congrFun (congrFun z i) j
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
      have := (h.pow_mul_eq_zero (by omega) _).1 e
      rwa [show t - s = s by omega] at this
    constructor
    · intro z
      change x * (π ^ s • (M : Matrix (Fin 2) (Fin 2) R)) = 0 at z
      rw [Matrix.mul_smul] at z
      apply back
      have := congrArg (· * (↑M⁻¹ : Matrix (Fin 2) (Fin 2) R)) z
      simpa only [Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
        Matrix.zero_mul] using this
    · intro z
      change (π ^ s • (M : Matrix (Fin 2) (Fin 2) R)) * x = 0 at z
      rw [Matrix.smul_mul] at z
      apply back
      have := congrArg ((↑M⁻¹ : Matrix (Fin 2) (Fin 2) R) * ·) z
      simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
        Matrix.mul_zero] using this
  have proper : ∀ x y, x ≠ y → x * y = 0 → c x ≠ c y ∧ c y ≠ c x := by
    intro x y ne z
    suffices c x ≠ c y from ⟨this, this.symm⟩
    intro e
    have e := congrArg Subtype.val e
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · simp only [c, dif_pos hx, dif_pos hy] at e
      exact ne e
    · simp only [c, dif_pos hx, dif_neg hy] at e
      exact (safe (f ⟨⟨lvl y, (spec y hy).1⟩, col _ y⟩) y hy).2 (e ▸ z)
    · simp only [c, dif_neg hx, dif_pos hy] at e
      exact (safe (f ⟨⟨lvl x, (spec x hx).1⟩, col _ x⟩) x hx).1 (e ▸ z)
    · simp only [c, dif_neg hx, dif_neg hy] at e
      have e := f.injective (Subtype.ext e)
      obtain ⟨-, dx, nx⟩ := spec x hx
      obtain ⟨-, dy, ny⟩ := spec y hy
      have key : ∀ (a b : Fin s) (ha : lvl x = a) (hb : lvl y = b),
          (⟨a, col a x⟩ : Σ v : Fin s, Fin (N v)) = ⟨b, col b y⟩ → False := by
        intro a b ha hb k
        obtain ⟨k1, k2⟩ := Sigma.mk.inj_iff.1 k
        subst k1
        exact hcol a x y (ha ▸ dx) (ha ▸ nx) (hb ▸ dy) (hb ▸ ny) ne z (eq_of_heq k2)
      exact key _ _ rfl rfl e
  have cc : Fintype.card B = q ^ (4 * s) := by rw [Fintype.card_coe, cB]
  set φ := Fintype.equivFinOfCardEq cc with hφ
  refine ⟨fun x => φ (c x), fun x y ne adj e => ?_⟩
  have e := φ.injective e
  rcases adj with z | z
  · exact (proper x y ne z).1 e
  · exact (proper y x ne.symm z).1 e.symm

/-! ### Principal ideal rings -/

/-- If every local factor of `R` has even nilpotency index, then `Γ(M₂(R))` is weakly perfect. -/
theorem chromaticNumber_pir {R : Type*} [CommRing R] {ι : Type} [Fintype ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (f : R ≃+* ∀ i, S i)
    (π : ∀ i, S i) (q s : ι → ℕ) (hs : ∀ i, 1 ≤ s i)
    (h : ∀ i, Chain (π i) (2 * s i) (q i)) :
    (zdg (Matrix (Fin 2) (Fin 2) R)).chromaticNumber
        = (∏ i, q i ^ (4 * s i) - 1 : ℕ) ∧
      (zdg (Matrix (Fin 2) (Fin 2) R)).cliqueNum = ∏ i, q i ^ (4 * s i) - 1 := by
  have clique : (zdg (Matrix (Fin 2) (Fin 2) R)).cliqueNum = ∏ i, q i ^ (4 * s i) - 1 := by
    rw [cliqueNum_matrix_pir S f π (fun i => 2 * s i) q h le_rfl (by omega) (.inl rfl)]
    have e1 : ∀ i, mm 2 (q i) (2 * s i) = q i ^ (4 * s i) := fun i => by
      unfold mm
      rw [if_pos (even_two_mul _), show 2 * s i / 2 = s i by omega]
      norm_num
    have e2 : ∀ i, ee 2 (2 * s i) = 0 := fun i => by
      unfold ee
      rw [if_pos (even_two_mul _)]
    simp only [e1, e2, sum_const_zero, add_zero]
  refine ⟨?_, clique⟩
  have : Finite R := Finite.of_equiv _ f.toEquiv.symm
  have : Finite (Matrix (Fin 2) (Fin 2) R) := inferInstanceAs (Finite (Fin 2 → Fin 2 → R))
  have : Finite {x : Matrix (Fin 2) (Fin 2) R // ZdgPIR.IsVertex x} := inferInstance
  refine le_antisymm ?_ ?_
  swap
  · rw [← clique]
    exact SimpleGraph.cliqueNum_le_chromaticNumber
  choose col hcol using fun i => colour_chain (h i) (hs i) rfl
  set e := f.mapMatrix.trans (matPi 2 S) with he
  set c0 : ∀ i, Fin (q i ^ (4 * s i)) := fun i => col i 0 with hc0
  have proper : ∀ x y : Matrix (Fin 2) (Fin 2) R, x ≠ y → x * y = 0 ∨ y * x = 0 →
      (fun i => col i (e x i)) ≠ fun i => col i (e y i) := by
    intro x y ne adj c
    have ne' : e x ≠ e y := fun k => ne (e.injective k)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne'
    refine hcol i _ _ hi ?_ (congrFun c i)
    rcases adj with z | z
    · left
      have := congrArg (fun m => e m i) z
      simpa using this
    · right
      have := congrArg (fun m => e m i) z
      simpa using this
  have e0 : (fun i => col i (e 0 i)) = c0 := by
    funext i
    simp [hc0]
  have nz : ∀ x : {x : Matrix (Fin 2) (Fin 2) R // ZdgPIR.IsVertex x}, (fun i => col i (e x.1 i)) ≠ c0 :=
    fun x => e0 ▸ proper x.1 0 x.2.1 (.inl (mul_zero _))
  let C : (zdg (Matrix (Fin 2) (Fin 2) R)).Coloring {c : ∀ i, Fin (q i ^ (4 * s i)) // c ≠ c0} :=
    SimpleGraph.Coloring.mk (fun x => ⟨_, nz x⟩) fun {x y} adj k =>
      proper x.1 y.1 (fun k' => adj.1 (Subtype.ext k')) adj.2 (congrArg Subtype.val k)
  have := C.colorable
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_pi] at this
  simp only [Fintype.card_fin] at this
  exact this.chromaticNumber_le

/-- `Γ(M₂(ℤ/n²ℤ))` is weakly perfect, with `χ = ω = n ^ 4 - 1`. -/
theorem chromaticNumber_zmod_sq (n : ℕ) (hn : n ≠ 0) :
    (zdg (Matrix (Fin 2) (Fin 2) (ZMod (n ^ 2)))).chromaticNumber = (n ^ 4 - 1 : ℕ) ∧
      (zdg (Matrix (Fin 2) (Fin 2) (ZMod (n ^ 2)))).cliqueNum = n ^ 4 - 1 := by
  have hm : n ^ 2 ≠ 0 := pow_ne_zero _ hn
  have pf : (n ^ 2).primeFactors = n.primeFactors := Nat.primeFactors_pow n two_ne_zero
  have fac : ∀ p, (n ^ 2).factorization p = 2 * n.factorization p := fun p => by
    rw [Nat.factorization_pow]
    rfl
  have pr : ∀ p : (n ^ 2).primeFactors, Fact (p : ℕ).Prime := fun p =>
    ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have pos : ∀ p : (n ^ 2).primeFactors, 1 ≤ n.factorization p := fun p =>
    (Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors (pf ▸ p.2))
  have : ∀ p : (n ^ 2).primeFactors, NeZero ((p : ℕ) ^ (n ^ 2).factorization p) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have ch : ∀ p : (n ^ 2).primeFactors,
      Chain ((p : ℕ) : ZMod ((p : ℕ) ^ (n ^ 2).factorization p)) (2 * n.factorization p) p := by
    intro p
    have key : ∀ k, k = 2 * n.factorization p →
        (∀ [NeZero ((p : ℕ) ^ k)], True) → Chain ((p : ℕ) : ZMod ((p : ℕ) ^ k)) k p :=
      fun k hk _ => chain_zmod _ _ (by have := pos p; omega)
    have := chain_zmod (p : ℕ) ((n ^ 2).factorization p) (by rw [fac]; have := pos p; omega)
    exact (fac p) ▸ this
  have prod : ∏ p : (n ^ 2).primeFactors, (p : ℕ) ^ (4 * n.factorization p) = n ^ 4 := by
    rw [prod_coe_sort (n ^ 2).primeFactors fun p => p ^ (4 * n.factorization p), pf]
    have e : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have := Nat.prod_factorization_pow_eq_self hn
      rwa [Finsupp.prod, Nat.support_factorization] at this
    conv_rhs => rw [← e]
    rw [← prod_pow]
    exact prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
  have := chromaticNumber_pir (R := ZMod (n ^ 2))
    (fun p : (n ^ 2).primeFactors => ZMod ((p : ℕ) ^ (n ^ 2).factorization p))
    (ZMod.equivPi _ hm) (fun p => ((p : ℕ) : ZMod ((p : ℕ) ^ (n ^ 2).factorization p)))
    (fun p => p) (fun p => n.factorization p) pos ch
  rwa [prod] at this

end ZdgEven
