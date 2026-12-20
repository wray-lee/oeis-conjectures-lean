module

public import Proofs.CLoop58CriterionCore
public import Mathlib.Order.RelClasses
public import Mathlib.SetTheory.Cardinal.Order

/-! Blocks: from a linear order, a nonzero `h : Q → Bool`, and sign parameters `A B P`,
define the global factor set `f` (`blockF`), and prove the unit row/column, diagonal
values, I1, I2, mixed-block edge conditions, and an even/odd partner at every point.
Sign-parameter form: `A B P` appear explicitly in signatures and no Linear instance is
assumed; Extension supplies `P A B` via `exists_swap_invol`.

Steiner blocks: for distinct nonidentity `x y`, the third point `q x y` is again
nonidentity and distinct, so `{x, y, q x y}` is a block. `h (q x y) = h x ≠ h y` gives
two types: all-even, or one even and two odd. All-even blocks are oriented by
increasing order (forward edges `p→q→r→p`); a mixed block has a unique even point `u`
and odd points `v<w` in increasing order, with table:
`f(u,u)=A, f(u,v)=0, f(u,w)=A; f(v,u)=B, f(v,v)=0, f(v,w)=A; f(w,u)=0, f(w,v)=0, f(w,w)=0`.
Discriminant: even row / odd column looks at `y < q x y` (whether `y` is the smaller odd
point), odd row / even column looks at `x < q x y`, odd/odd looks at `x < y`, independent
of the relative positions of `u,v,w`. -/

@[expose] public section

namespace CLoop58.Criterion.Blocks

open CLoop58.Criterion

universe u v

variable {K : Type u} [AddCommGroup K] {Q : Type v} {e : Q} {q : Q → Q → Q}

theorem bool_cases (b : Bool) : b = false ∨ b = true := by cases b <;> simp

/-- Three-point normalisation for `h`: `h (q x y)` is boolean xor. -/
theorem hVal_q {h : Q → Bool} (hh : ∀ x y, h (q x y) = (if h x then !(h y) else h y))
    (x y : Q) : h (q x y) = (h x != h y) := by
  rw [hh]
  rcases bool_cases (h x) with hx | hx <;> rcases bool_cases (h y) with hy | hy <;> simp [hx, hy]

/-- The action `phi_x = P^{h x}`. -/
def phiVal (P : K ≃+ K) (h : Q → Bool) (x : Q) (a : K) : K :=
  if h x then P a else a

theorem phiVal_false (P : K ≃+ K) (h : Q → Bool) {x : Q} (hx : h x = false) (a : K) :
    phiVal P h x a = a := by simp [phiVal, hx]

theorem phiVal_true (P : K ≃+ K) (h : Q → Bool) {x : Q} (hx : h x = true) (a : K) :
    phiVal P h x a = P a := by simp [phiVal, hx]

theorem phiVal_zero (P : K ≃+ K) (h : Q → Bool) (x : Q) : phiVal P h x 0 = 0 := by
  rcases bool_cases (h x) with hx | hx
  · rw [phiVal_false P h hx]
  · rw [phiVal_true P h hx, map_zero]

theorem phiVal_add (P : K ≃+ K) (h : Q → Bool) (x : Q) (a b : K) :
    phiVal P h x (a + b) = phiVal P h x a + phiVal P h x b := by
  rcases bool_cases (h x) with hx | hx
  · rw [phiVal_false P h hx, phiVal_false P h hx, phiVal_false P h hx]
  · rw [phiVal_true P h hx, phiVal_true P h hx, phiVal_true P h hx, map_add]

theorem phiVal_one {P : K ≃+ K} {h : Q → Bool} (he : h e = false) (a : K) :
    phiVal P h e a = a := phiVal_false P h he a

theorem phiVal_mul (P : K ≃+ K) (h : Q → Bool)
    (hh : ∀ x y, h (q x y) = (h x != h y))
    (hPP : ∀ x, P (P x) = x) (x y : Q) (a : K) :
    phiVal P h (q x y) a = phiVal P h x (phiVal P h y a) := by
  rcases bool_cases (h x) with hx | hx <;> rcases bool_cases (h y) with hy | hy <;>
    simp [phiVal, hh, hx, hy, hPP]

/-- Diagonal value `d x = f x x`; the action fixes diagonal values. -/
def dval (A : K) (h : Q → Bool) (x : Q) : K :=
  if h x then 0 else A

theorem phiVal_dval (P : K ≃+ K) (A : K) (h : Q → Bool) (x : Q) :
    phiVal P h x (dval A h x) = dval A h x := by
  rcases bool_cases (h x) with hx | hx <;> simp [phiVal, dval, hx]

/-- Mixed-block table (row `x`, column `y`); `q` gives the third point explicitly to decide the smaller odd point. -/
def mixF (h : Q → Bool) [LinearOrder Q] (q : Q → Q → Q) (A B : K) (x y : Q) : K :=
  if h x = false then
    (if y < q x y then 0 else A)
  else
    (if h y = false then (if x < q x y then B else 0)
     else (if x < y then A else 0))

/-- Forward-edge test for an all-even block: `x → y` along the increasing cyclic direction. -/
def cycP [LinearOrder Q] (x y : Q) : Prop :=
  (x < y ∧ y < q x y) ∨ (y < q x y ∧ q x y < x) ∨ (q x y < x ∧ x < y)

/-- Under a LinearOrder the three atoms are decidable, hence so is `cycP`. -/
instance cycP_decidable [LinearOrder Q] (x y : Q) : Decidable (cycP (q := q) x y) :=
  inferInstanceAs (Decidable ((x < y ∧ y < q x y) ∨ (y < q x y ∧ q x y < x) ∨ (q x y < x ∧ x < y)))

/-- Global factor set: unit row and column are 0, the diagonal is `dval`, all-even blocks
follow the cyclic direction, and mixed blocks use the `mixF` table. -/
noncomputable def blockF (A B : K) (h : Q → Bool) [LinearOrder Q]
    (e : Q) (q : Q → Q → Q) (x y : Q) : K :=
  if x = e then 0
  else if y = e then 0
  else if x = y then if h x then 0 else A
  else if h x = false ∧ h y = false then (if cycP (q := q) x y then A else 0)
  else mixF h q A B x y

theorem blockF_unit_left (A B : K) (h : Q → Bool) [LinearOrder Q] (y : Q) :
    blockF A B h e q e y = 0 := by
  simp [blockF]

theorem blockF_unit_right (A B : K) (h : Q → Bool) [LinearOrder Q] (x : Q) :
    blockF A B h e q x e = 0 := by
  by_cases hx : x = e <;> simp [blockF, hx]

theorem blockF_diag (A B : K) (h : Q → Bool) [LinearOrder Q]
    (x : Q) (hx : x ≠ e) : blockF A B h e q x x = dval A h x := by
  by_cases hxe : x = e
  · exact absurd hxe hx
  · rcases bool_cases (h x) with hx' | hx' <;> simp [blockF, dval, hx, hx']

/-- Steiner difference: the third point of two distinct nonidentity points is nonidentity and distinct from both. -/
theorem third_distinct (s : Steiner e q) {x y : Q} (hx : x ≠ e) (hy : y ≠ e) (hxy : x ≠ y) :
    q x y ≠ e ∧ q x y ≠ x ∧ q x y ≠ y := by
  have h1 : q x y ≠ e := by
    intro h
    have h2 := s.alt x y
    rw [h, s.comm x e, s.unit] at h2
    exact hxy h2
  have h2 : q x y ≠ x := by
    intro h
    have hb : q x (q x y) = y := s.alt x y
    rw [h, s.square] at hb
    exact hy hb.symm
  have h3 : q x y ≠ y := by
    intro h
    have hb : q y (q y x) = x := s.alt y x
    rw [s.comm y x, h, s.square] at hb
    exact hx hb.symm
  exact ⟨h1, h2, h3⟩

theorem q_comm3 (s : Steiner e q) (x y : Q) : q (q x y) y = x := by
  rw [s.comm (q x y) y, s.comm x y, s.alt]

/-! ### Edge-value lemmas (four parity patterns) -/

theorem blockF_evenEven (A B : K) (h : Q → Bool) [LinearOrder Q]
    {x y : Q} (hx : x ≠ e) (hy : y ≠ e) (hxy : x ≠ y)
    (hxe : h x = false) (hye : h y = false) :
    blockF A B h e q x y = (if cycP (q := q) x y then A else 0) := by
  simp [blockF, hx, hy, hxy, hxe, hye]

theorem blockF_evenOdd (A B : K) (h : Q → Bool) [LinearOrder Q]
    {x y : Q} (hx : x ≠ e) (hy : y ≠ e) (hxy : x ≠ y)
    (hxe : h x = false) (hyt : h y = true) :
    blockF A B h e q x y = (if y < q x y then 0 else A) := by
  have hmix : ¬ (h x = false ∧ h y = false) := by simp [hyt]
  simp [blockF, mixF, hx, hy, hxy, hxe, hyt, hmix]

theorem blockF_oddEven (A B : K) (h : Q → Bool) [LinearOrder Q]
    {x y : Q} (hx : x ≠ e) (hy : y ≠ e) (hxy : x ≠ y)
    (hxt : h x = true) (hye : h y = false) :
    blockF A B h e q x y = (if x < q x y then B else 0) := by
  have hmix : ¬ (h x = false ∧ h y = false) := by simp [hxt]
  simp [blockF, mixF, hx, hy, hxy, hxt, hye, hmix]

theorem blockF_oddOdd (A B : K) (h : Q → Bool) [LinearOrder Q]
    {x y : Q} (hx : x ≠ e) (hy : y ≠ e) (hxy : x ≠ y)
    (hxt : h x = true) (hyt : h y = true) :
    blockF A B h e q x y = (if x < y then A else 0) := by
  have hmix : ¬ (h x = false ∧ h y = false) := by simp [hxt]
  simp [blockF, mixF, hx, hy, hxy, hxt, hyt, hmix]

/-! ### Complementarity of the cyclic direction -/

theorem cycP_col_compl {x y z : Q} (hxy : x ≠ y) (hyz : y ≠ z) (hzy : z ≠ x)
    (hzx : q z y = x) (hxyz : q x y = z) [LinearOrder Q] :
    (cycP (q := q) z y ↔ ¬ cycP (q := q) x y) := by
  simp only [cycP, hzx, hxyz]
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
    rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hzy with h3 | h3 <;>
    simp [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]

theorem cycP_row_compl {y z w : Q} (hyz : y ≠ z) (hzw : z ≠ w) (hwy : w ≠ y)
    (hyzw : q y z = w) (hywz : q y w = z) [LinearOrder Q] :
    (cycP (q := q) y w ↔ ¬ cycP (q := q) y z) := by
  simp only [cycP, hyzw, hywz]
  rcases lt_or_gt_of_ne hyz with h1 | h1 <;>
    rcases lt_or_gt_of_ne hzw with h2 | h2 <;>
    rcases lt_or_gt_of_ne hwy with h3 | h3 <;>
    simp [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]

/-! ### An even/odd partner at every point -/

theorem exists_partner (h : Q → Bool)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (s : Steiner e q) (hmt : MoreThanTwo e) (hodd : ∃ o, h o = true)
    {z : Q} (hz : z ≠ e) : ∃ t, t ≠ e ∧ h t ≠ h z := by
  obtain ⟨o, ho⟩ := hodd
  have hoe : o ≠ e := fun hov => by rw [hov, he] at ho; exact Bool.false_ne_true ho
  by_cases hzodd : h z = true
  · have hex : ∃ w : Q, w ≠ e ∧ w ≠ z := by
      obtain ⟨a, b, ha, hb, hab⟩ := hmt
      by_cases haz : a = z
      · exact ⟨b, hb, fun hbz => hab (haz.trans hbz.symm)⟩
      · exact ⟨a, ha, haz⟩
    obtain ⟨w, hw, hwz⟩ := hex
    by_cases hwe : h w = false
    · exact ⟨w, hw, by simp [hwe, hzodd]⟩
    · have hwt : h w = true := by
        rcases bool_cases (h w) with hwf | hwt
        · exact absurd hwf hwe
        · exact hwt
      refine ⟨q w z, (third_distinct s hw hz hwz).1, ?_⟩
      rw [hh, hwt, hzodd]
      simp
  · have hzf : h z = false := by
      rcases bool_cases (h z) with hzf | hzt
      · exact hzf
      · exact absurd hzt hzodd
    exact ⟨o, hoe, by simp [ho, hzf]⟩

/-! ### I1 / I2: nondegenerate columns/rows (degenerate cases are handled separately in Extension) -/

theorem i1_col (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q] (P : K ≃+ K)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (hPP : ∀ x, P (P x) = x) (hPA : P A = B) (hAA : A + A = 0)
    {x y : Q} (hx : x ≠ e) (hy : y ≠ e) (hxy : x ≠ y) :
    blockF A B h e q x y + blockF A B h e q (q x y) y = phiVal P h x (dval A h y) := by
  obtain ⟨hze, hzx, hzy⟩ := third_distinct s hx hy hxy
  have hzyx : q (q x y) y = x := q_comm3 s x y
  have hhz : h (q x y) = (h x != h y) := hh x y
  rcases bool_cases (h x) with hxf | hxt <;> rcases bool_cases (h y) with hyf | hyt
  · -- all-even (x, y, z even): cycPs in the column are complementary, one A and one 0; the action is the identity, d=A
    have hze' : h (q x y) = false := by simp [hhz, hxf, hyf]
    have hcomp : cycP (q := q) (q x y) y ↔ ¬ cycP (q := q) x y :=
      cycP_col_compl hxy (Ne.symm hzy) hzx hzyx rfl
    rw [blockF_evenEven A B h hx hy hxy hxf hyf,
        blockF_evenEven A B h hze hy hzy hze' hyf,
        phiVal_false P h hxf, show dval A h y = A by simp [dval, hyf]]
    by_cases hc : cycP (q := q) x y
    · have hc2 : ¬ cycP (q := q) (q x y) y := fun hcc => (hcomp.mp hcc) hc
      simp [hc, hc2]
    · have hc2 : cycP (q := q) (q x y) y := hcomp.mpr hc
      simp [hc, hc2, hAA]
  · -- x even, y odd, z odd. f(x,y)=if y<z then 0 else A;
    -- f(z,y)=if z<y then A else 0. If y<z both terms are 0; if z<y both terms are A, so
    -- the sum is A+A=0. In both cases the sum is 0. The right side is phi_x(d_y)=id(0)=0.
    have hzt : h (q x y) = true := by simp [hhz, hxf, hyt]
    rw [blockF_evenOdd A B h hx hy hxy hxf hyt,
        blockF_oddOdd A B h hze hy hzy hzt hyt,
        phiVal_false P h hxf, show dval A h y = 0 by simp [dval, hyt]]
    rcases lt_or_gt_of_ne (Ne.symm hzy) with hlt | hgt
    · -- z < y: f(x,y)=A (y<z false), f(z,y)=A, so the sum is 0
      simp [hlt, not_lt_of_gt hlt, hAA]
    · -- remaining branch: after rewriting with the order hypothesis, close with hAA
      simp only [hgt, not_lt_of_gt hgt, if_false, if_true, add_zero, zero_add]
      exact hAA
  · -- x odd, y even, z odd. f(x,y) uses x<q x y=z, f(z,y) uses z<q z y=x;
    -- the two comparisons are complementary, so exactly one branch gives B; phi_x(d_y)=P(A)=B.
    have hzt : h (q x y) = true := by simp [hhz, hxt, hyf]
    have hqzy : q (q x y) y = x := hzyx
    rw [blockF_oddEven A B h hx hy hxy hxt hyf,
        blockF_oddEven A B h hze hy hzy hzt hyf,
        phiVal_true P h hxt, show dval A h y = A by simp [dval, hyf], hPA, hqzy]
    rcases lt_or_gt_of_ne (Ne.symm hzx) with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  · -- both odd, z even. f(x,y)=if x<y then A else 0;
    -- f(z,y): z even, y odd, equals if y<q z y=x then 0 else A.
    -- If x<y then f(x,y)=A, f(z,y)=A, giving 0; if y<x both terms are 0. phi_x(0)=0.
    have hzf : h (q x y) = false := by simp [hhz, hxt, hyt]
    have hqzy : q (q x y) y = x := hzyx
    rw [blockF_oddOdd A B h hx hy hxy hxt hyt,
        blockF_evenOdd A B h hze hy hzy hzf hyt,
        phiVal_true P h hxt, show dval A h y = 0 by simp [dval, hyt], map_zero, hqzy]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt, hAA]
    · simp [hgt, not_lt_of_gt hgt]

theorem i2_row (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q] (P : K ≃+ K)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (hPP : ∀ x, P (P x) = x) (hPA : P A = B) (hPB : P B = A) (hAA : A + A = 0)
    {y z : Q} (hy : y ≠ e) (hz : z ≠ e) (hyz : y ≠ z) :
    phiVal P h y (blockF A B h e q y z) + blockF A B h e q y (q y z) = dval A h y := by
  obtain ⟨hwe, hwz, hwy⟩ := third_distinct s hy hz hyz
  have hywz : q y (q y z) = z := s.alt y z
  have hhw : h (q y z) = (h y != h z) := hh y z
  rcases bool_cases (h y) with hyf | hyt <;> rcases bool_cases (h z) with hzf | hzt
  · -- all-even row: cycPs in the row are complementary, one A and one 0; phi=id, d=A
    have hwf : h (q y z) = false := by simp [hhw, hyf, hzf]
    have hcomp : cycP (q := q) y (q y z) ↔ ¬ cycP (q := q) y z :=
      cycP_row_compl hyz (Ne.symm hwy) hwz rfl hywz
    rw [blockF_evenEven A B h hy hz hyz hyf hzf,
        blockF_evenEven A B h hy hwe (Ne.symm hwz) hyf hwf,
        phiVal_false P h hyf, show dval A h y = A by simp [dval, hyf]]
    by_cases hc : cycP (q := q) y z
    · have hc2 : ¬ cycP (q := q) y (q y z) := fun hcc => (hcomp.mp hcc) hc
      simp [hc, hc2]
    · have hc2 : cycP (q := q) y (q y z) := hcomp.mpr hc
      simp [hc, hc2, hAA]
  · -- y even, z odd (mixed row y=u): f(y,z)=if z<w then 0 else A; f(y,w)=if w<z then 0 else A.
    -- If z<w: 0 + A; if w<z: A + 0; the sum is A either way. phi=id, d=A.
    have hwt : h (q y z) = true := by simp [hhw, hyf, hzt]
    rw [blockF_evenOdd A B h hy hz hyz hyf hzt,
        blockF_evenOdd A B h hy hwe (Ne.symm hwz) hyf hwt,
        phiVal_false P h hyf, show dval A h y = A by simp [dval, hyf], hywz]
    rcases lt_or_gt_of_ne (Ne.symm hwy) with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  · -- y odd, z even (mixed row, y odd): both terms use the comparison y<w, w=q y z.
    -- f(y,z)=if y<w then B else 0; f(y,w)=if y<w then A else 0.
    -- If y<w: P(B)+A=A+A=0; if y>w: 0. d=0.
    have hwt : h (q y z) = true := by simp [hhw, hyt, hzf]
    rw [blockF_oddEven A B h hy hz hyz hyt hzf,
        blockF_oddOdd A B h hy hwe (Ne.symm hwz) hyt hwt,
        phiVal_true P h hyt, show dval A h y = 0 by simp [dval, hyt]]
    rcases lt_or_gt_of_ne (show y ≠ q y z from Ne.symm hwz) with hlt | hgt
    · simp [hlt, hPB, hAA]
    · simp [hgt, not_lt_of_gt hgt]
  · -- both odd (y odd, z odd, w=q y z even): both terms use the comparison y<z (q y w=z).
    -- f(y,z)=if y<z then A else 0；f(y,w)=if y<z then B else 0。
    -- If y<z: P(A)+B=B+B; B+B=0 from P(A+A)=P(0) with hPA; if y>z: 0. d=0.
    have hwf : h (q y z) = false := by simp [hhw, hyt, hzt]
    have hBB : B + B = 0 := by
      have := congrArg (fun a => P a) hAA
      rw [map_add, hPA, map_zero] at this
      exact this
    rw [blockF_oddOdd A B h hy hz hyz hyt hzt,
        blockF_oddEven A B h hy hwe (Ne.symm hwz) hyt hwf,
        phiVal_true P h hyt, show dval A h y = 0 by simp [dval, hyt], hywz]
    rcases lt_or_gt_of_ne hyz with hlt | hgt
    · simp [hlt, hPA, hBB]
    · simp [hgt, not_lt_of_gt hgt]


/-! ### Global I1 / I2 (degenerate cases x=e, x=y, z=e, z=y handled via diagonal and unit row/column) -/

theorem col_glob (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q] (P : K ≃+ K)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (hPP : ∀ x, P (P x) = x) (hPA : P A = B) (hAA : A + A = 0) (x y : Q) :
    blockF A B h e q x y + blockF A B h e q (q x y) y = phiVal P h x (blockF A B h e q y y) := by
  by_cases hye : y = e
  · rw [hye, blockF_unit_right, blockF_unit_right, blockF_unit_left, phiVal_zero]
    simp
  by_cases hxe : x = e
  · rw [hxe] at *
    have h1 : q e y = y := s.unit y
    rw [h1, blockF_unit_left, phiVal_one he, zero_add]
  by_cases hxyeq : x = y
  · rw [hxyeq] at *
    have h1 : q y y = e := s.square y
    rw [h1, blockF_unit_left, add_zero]
    simp only [blockF_diag A B h y hye, phiVal_dval]
  · rw [blockF_diag A B h y hye]
    exact i1_col s A B h P hh he hPP hPA hAA hxe hye hxyeq

theorem row_glob (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q] (P : K ≃+ K)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (hPP : ∀ x, P (P x) = x) (hPA : P A = B) (hPB : P B = A) (hAA : A + A = 0) (y z : Q) :
    phiVal P h y (blockF A B h e q y z) + blockF A B h e q y (q y z) = blockF A B h e q y y := by
  by_cases hye : y = e
  · rw [hye] at *
    simp [blockF_unit_left, phiVal_one he]
  by_cases hze : z = e
  · rw [hze] at *
    have h1 : q y e = y := by rw [s.comm y e]; exact s.unit y
    rw [h1, blockF_unit_right, blockF_diag A B h y hye]
    simp [phiVal_zero]
  by_cases hyzeq : y = z
  · have h1 : q y y = e := s.square y
    rw [hyzeq] at h1 ⊢
    have hzne : z ≠ e := by
      intro hzz
      apply hye
      exact hyzeq.trans hzz
    rw [h1, blockF_unit_right, blockF_diag A B h z hzne, phiVal_dval]
    simp
  · rw [blockF_diag A B h y hye]
    exact i2_row s A B h P hh he hPP hPA hPB hAA hye hze hyzeq

/-! ### Mixed-block edge conditions (for the two-ordered-pair six-edge form of Core.mixed_pair) -/

theorem mixed_edges (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q]
    {p t : Q} (hp : p ≠ e) (ht : t ≠ e) (hpt : p ≠ t)
    (hpe : h p = false) (htt : h t = true) (hh : ∀ x y, h (q x y) = (h x != h y)) :
    (blockF A B h e q p t = 0 ∧ blockF A B h e q t p = B ∧
        blockF A B h e q p (q p t) = A ∧ blockF A B h e q (q p t) p = 0 ∧
        blockF A B h e q t (q p t) = A ∧ blockF A B h e q (q p t) t = 0) ∨
    (blockF A B h e q p t = A ∧ blockF A B h e q t p = 0 ∧
        blockF A B h e q p (q p t) = 0 ∧ blockF A B h e q (q p t) p = B ∧
        blockF A B h e q t (q p t) = 0 ∧ blockF A B h e q (q p t) t = A) := by
  obtain ⟨hze, hzp, hzt⟩ := third_distinct s hp ht hpt
  have hpt_third : q p t ≠ e ∧ q p t ≠ p ∧ q p t ≠ t := ⟨hze, hzp, hzt⟩
  have hht : h (q p t) = true := by rw [hh]; simp [hpe, htt]
  have hqtp : q (q p t) p = t := by rw [s.comm (q p t) p]; exact s.alt p t
  have hqpt : q (q p t) t = p := by
    rw [s.comm (q p t) t, s.comm p t]
    exact s.alt t p
  -- Derive the six hexagon edges from the parity edge-value lemmas and order dichotomy; the target branch is decided by the order of t and q p t
  rcases lt_or_gt_of_ne (show t ≠ q p t from Ne.symm hzt) with hlt | hgt
  · left
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [blockF_evenOdd A B h hp ht hpt hpe htt]
      simp [hlt, not_lt_of_gt hlt]
    · rw [blockF_oddEven A B h ht hp (Ne.symm hpt) htt hpe, s.comm t p]
      simp [hlt, not_lt_of_gt hlt]
    · rw [blockF_evenOdd A B h hp hze (Ne.symm hzp) hpe hht, s.alt p t]
      simp [hlt, not_lt_of_gt hlt]
    · rw [blockF_oddEven A B h hze hp hzp hht hpe, hqtp]
      simp [hlt, not_lt_of_gt hlt]
    · rw [blockF_oddOdd A B h ht hze (Ne.symm hzt) htt hht]
      simp [hlt, not_lt_of_gt hlt]
    · rw [blockF_oddOdd A B h hze ht hzt hht htt]
      simp [hlt, not_lt_of_gt hlt]
  · right
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [blockF_evenOdd A B h hp ht hpt hpe htt]
      simp [hgt, not_lt_of_gt hgt]
    · rw [blockF_oddEven A B h ht hp (Ne.symm hpt) htt hpe, s.comm t p]
      simp [hgt, not_lt_of_gt hgt]
    · rw [blockF_evenOdd A B h hp hze (Ne.symm hzp) hpe hht, s.alt p t]
      simp [hgt, not_lt_of_gt hgt]
    · rw [blockF_oddEven A B h hze hp hzp hht hpe, hqtp]
      simp [hgt, not_lt_of_gt hgt]
    · rw [blockF_oddOdd A B h ht hze (Ne.symm hzt) htt hht]
      simp [hgt, not_lt_of_gt hgt]
    · rw [blockF_oddOdd A B h hze ht hzt hht htt]
      simp [hgt, not_lt_of_gt hgt]

end CLoop58.Criterion.Blocks
