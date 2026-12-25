import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Proofs.DexTam

/-!
# Counting dexter upper ideals and modern intervals with a given minimum

Both numbers are the value at `1` of the polynomial `P w`.
-/

noncomputable section

open Polynomial Relation

namespace Dexter

open T

/-! ### Two operators on polynomials -/

/-- The divided difference `(p - p(1)) / (X - 1)`. -/
def dd (p : ℤ[X]) : ℤ[X] := p /ₘ (X - C 1)

lemma mul_dd (p : ℤ[X]) : (X - 1) * dd p = p - C (p.eval 1) := by
  have h := modByMonic_add_div p (X - C (1 : ℤ))
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  rw [dd]
  simp only [map_one] at h ⊢
  linear_combination h

lemma cancel {p q : ℤ[X]} (h : (X - 1) * p = (X - 1) * q) : p = q :=
  mul_left_cancel₀ (by simpa using X_sub_C_ne_zero (1 : ℤ)) h

lemma dd_add (p q : ℤ[X]) : dd (p + q) = dd p + dd q := by
  apply cancel
  have h := mul_dd (p + q)
  rw [eval_add, C_add] at h
  linear_combination h - mul_dd p - mul_dd q

lemma dd_mul (p q : ℤ[X]) : dd (p * q) = p * dd q + C (q.eval 1) * dd p := by
  apply cancel
  have h := mul_dd (p * q)
  rw [eval_mul, C_mul] at h
  linear_combination h - p * mul_dd q - C (q.eval 1) * mul_dd p

lemma dd_C (c : ℤ) : dd (C c) = 0 := by
  apply cancel
  rw [mul_dd]; simp

lemma dd_one : dd 1 = 0 := by simpa using dd_C 1

lemma dd_X : dd X = 1 := by
  apply cancel
  rw [mul_dd]; simp

lemma dd_X_mul (p : ℤ[X]) : dd (X * p) = X * dd p + C (p.eval 1) := by
  rw [dd_mul, dd_X, mul_one]

/-- The operator `X ^ k ↦ X + X ^ 2 + ⋯ + X ^ (k + 1)`. -/
def N (p : ℤ[X]) : ℤ[X] := X * (p + dd p)

lemma N_add (p q : ℤ[X]) : N (p + q) = N p + N q := by
  simp only [N, dd_add]; ring

lemma N_C_mul (c : ℤ) (p : ℤ[X]) : N (C c * p) = C c * N p := by
  simp only [N, dd_mul, dd_C]; ring

lemma N_zero : N 0 = 0 := by simpa using N_C_mul 0 0

lemma N_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) : N (∑ i ∈ s, f i) = ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, N_add, ih]

lemma eval_N (p : ℤ[X]) : (N p).eval 1 = p.eval 1 + (dd p).eval 1 := by simp [N]

lemma dd_N (p : ℤ[X]) : dd (N p) = N (dd p) + C ((N p).eval 1) := by
  rw [N, dd_X_mul, dd_add]
  simp [N]

/-- The polynomials attached to a path, read as a path (first component) and as a sequence. -/
def PT : T → ℤ[X] × ℤ[X]
  | nil => (1, 1)
  | node a t => ((PT t).2 * N (PT a).1, X * (PT a).1 * (PT t).2)

/-- The main polynomial. -/
def P (w : T) : ℤ[X] := (PT w).1
/-- Its multiplicative companion. -/
def S (w : T) : ℤ[X] := (PT w).2

@[simp] lemma P_nil : P nil = 1 := rfl
@[simp] lemma S_nil : S nil = 1 := rfl
lemma P_node (a t : T) : P (node a t) = S t * N (P a) := rfl
lemma S_node (a t : T) : S (node a t) = X * P a * S t := rfl

lemma S_split (c t : T) :
    S (node c t) + dd (S (node c t)) = P (node c t) + C ((P c).eval 1) * (S t + dd (S t)) := by
  have h : S (node c t) = S t * (X * P c) := by rw [S_node]; ring
  rw [h, dd_mul, dd_X_mul, P_node, N]
  simp only [eval_mul, eval_X, one_mul]
  ring

/-- Evaluation through a context. -/
def L : List T → ℤ[X] → ℤ
  | [], p => p.eval 1
  | t :: F, p => L F (S t * N p)

lemma L_add (F : List T) (p q : ℤ[X]) : L F (p + q) = L F p + L F q := by
  induction F generalizing p q with
  | nil => simp [L]
  | cons t F ih => simp only [L, N_add, mul_add, ih]

lemma L_C_mul (F : List T) (c : ℤ) (p : ℤ[X]) : L F (C c * p) = c * L F p := by
  induction F generalizing p with
  | nil => simp [L]
  | cons t F ih =>
    simp only [L, N_C_mul]
    rw [← ih]; congr 1; ring

lemma L_zero (F : List T) : L F 0 = 0 := by simpa using L_C_mul F 0 0

lemma eval_P_ctx (F : List T) (c : T) : (P (ctx F c)).eval 1 = L F (P c) := by
  induction F generalizing c with
  | nil => rfl
  | cons t F ih => simp only [ctx, L, ih, P_node]

lemma dd_P_node (b t : T) :
    dd (P (node b t)) = S t * N (dd (P b)) + C ((N (P b)).eval 1) * (S t + dd (S t)) := by
  rw [P_node, dd_mul, dd_N]; ring

/-! ### Finiteness -/

lemma finite_size (n : ℕ) : {t : T | size t ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton nil).subset fun t ht => ?_
    exact size_eq_zero.1 (Nat.le_zero.1 ht)
  | succ n ih =>
    refine ((Set.finite_singleton nil).union (ih.image2 node ih)).subset fun t ht => ?_
    cases t with
    | nil => exact Or.inl rfl
    | node a t =>
      have ht' : size a + size t + 1 ≤ n + 1 := ht
      exact Or.inr ⟨a, show size a ≤ n by omega, t, show size t ≤ n by omega, rfl⟩

lemma size_ctx (F : List T) (c c' : T) :
    size (ctx F c) + size c' = size (ctx F c') + size c := by
  induction F generalizing c c' with
  | nil => simp [ctx]; omega
  | cons t F ih =>
    have := ih (node c t) (node c' t)
    simp only [ctx, size_node] at this ⊢
    omega

lemma size_le_ctx (F : List T) (c : T) : size c ≤ size (ctx F c) := by
  have := size_ctx F c nil
  simp at this; omega

lemma fin_U (w : T) : {u | U w u}.Finite :=
  (finite_size (size w)).subset fun _ h => (U_size h).le

lemma fin_V (w : T) : {u | V w u}.Finite :=
  (finite_size (size w)).subset fun _ h => (V_size h).le

lemma fin_J (a : T) (F : List T) : (J a F).Finite := by
  refine ((finite_size (size a)).prod (finite_size (size (ctx F a)))).subset ?_
  rintro ⟨x, y⟩ ⟨p, c, -, h, h1, h2⟩
  have e := U_size h
  have e1 := U_size h1
  have e2 := U_size h2
  have e3 := size_ctx F c a
  simp only [size_app] at e e1 e2
  exact ⟨show size x ≤ size a by omega, show size y ≤ size (ctx F a) by omega⟩

lemma fin_A (b x t : T) (F : List T) : (A b x t F).Finite := by
  refine ((finite_size (size (node b (app x t)))).prod (finite_size (size (ctx F t)))).subset ?_
  rintro ⟨y, z⟩ ⟨t₁, t₂, rfl, h1, h2⟩
  have e1 := U_size h1
  have e2 := U_size h2
  have e3 := size_ctx F t₂ (app t₁ t₂)
  simp only [size_app, size_node] at e1 e2 e3
  exact ⟨show size y ≤ size (node b (app x (app t₁ t₂))) by simp; omega,
    show size z ≤ size (ctx F (app t₁ t₂)) by omega⟩

/-! ### The dexter side -/

/-- Size of the dexter upper ideal of `w`. -/
def d (w : T) : ℤ := ({u | U w u}.ncard : ℤ)
/-- Size of the componentwise upper ideal of `w`. -/
def v (w : T) : ℤ := ({u | V w u}.ncard : ℤ)

lemma d_nil : d nil = 1 := by
  have : {u | U nil u} = {nil} := by ext u; simp [U_nil]
  simp [d, this]

lemma v_nil : v nil = 1 := by
  have : {u | V nil u} = {nil} := by ext u; simp [V_nil]
  simp [v, this]

lemma v_node (a t : T) : v (node a t) = d a * v t := by
  have : {u | V (node a t) u} =
      (fun x : T × T => node x.1 x.2) '' ({u | U a u} ×ˢ {u | V t u}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists, V_node_iff]
    constructor
    · rintro ⟨a', t', rfl, h⟩; exact ⟨a', t', h, rfl⟩
    · rintro ⟨a', t', h, rfl⟩; exact ⟨a', t', rfl, h⟩
  rw [v, this, Set.ncard_image_of_injective, Set.ncard_prod, Nat.cast_mul]
  · rfl
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simpa using h

lemma d_node (a t : T) : d (node a t) = d (node a nil) * v t := by
  have : {u | U (node a t) u} =
      (fun x : T × T => app x.1 x.2) '' ({u | U (node a nil) u} ×ˢ {u | V t u}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    rw [U_node_iff]
    constructor
    · rintro ⟨a', t', rfl, h⟩; exact ⟨a', t', h, rfl⟩
    · rintro ⟨a', t', h, rfl⟩; exact ⟨a', t', rfl, h⟩
  rw [d, this, Set.InjOn.ncard_image, Set.ncard_prod, Nat.cast_mul]
  · rfl
  · rintro ⟨x, y⟩ ⟨-, hy⟩ ⟨x', y'⟩ ⟨-, hy'⟩ h
    obtain ⟨rfl, rfl⟩ := app_inj h ((V_size hy).trans (V_size hy').symm)
    rfl

lemma d_single (a : T) : d (node a nil) = d a + (J a []).ncard := by
  have : {u | U (node a nil) u} = (fun x => node x nil) '' {u | U a u} ∪
      (fun x : T × T => app x.1 (node x.2 nil)) '' J a [] := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.exists]
    rw [U_single_iff]
    constructor
    · rintro (⟨a', rfl, h⟩ | ⟨p, q, p', q', hp, h1, h2, h3, rfl⟩)
      · exact Or.inl ⟨a', h, rfl⟩
      · exact Or.inr ⟨p', q', ⟨p, q, hp, h1, h2, h3⟩, rfl⟩
    · rintro (⟨a', h, rfl⟩ | ⟨p', q', ⟨p, q, hp, h1, h2, h3⟩, rfl⟩)
      · exact Or.inl ⟨a', rfl, h⟩
      · exact Or.inr ⟨p, q, p', q', hp, h1, h2, h3, rfl⟩
  rw [d, this, Set.ncard_union_eq ?_ ((fin_U a).image _) ((fin_J a []).image _),
    Set.ncard_image_of_injective, Set.ncard_image_of_injective, Nat.cast_add]
  · rfl
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨rfl, rfl⟩ := snoc_inj h
    rfl
  · intro x y h
    simpa using h
  · rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨⟨p', q'⟩, ⟨p, q, hp, -, h2, -⟩, h⟩
    have h2' : p' ≠ nil := ne_nil_of_U hp h2
    cases p' with
    | nil => exact h2' rfl
    | node y z =>
      simp only [node_app, node.injEq] at h
      exact absurd (app_eq_nil.1 h.2).2 (by simp)

lemma d_snoc (b x c : T) : d (node b (app x (node c nil))) = d (node b x) * d c := by
  have h : ∀ x, v (app x (node c nil)) = v x * d c := by
    intro x
    induction x with
    | nil => simp [v_node, v_nil]
    | node a t _ ih => rw [node_app, v_node, v_node, ih, mul_assoc]
  rw [d_node, h, ← mul_assoc, ← d_node]

lemma A_nil (b x : T) (F : List T) :
    A b x nil F = {u | U (node b x) u} ×ˢ {u | U (ctx F nil) u} := by
  ext ⟨y, z⟩
  simp only [A, Set.mem_ofPred_eq, Set.mem_prod]
  constructor
  · rintro ⟨t₁, t₂, h, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := app_eq_nil.1 h.symm
    exact ⟨by simpa using h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨nil, nil, rfl, by simpa using h1, h2⟩

lemma A_node (b x c t : T) (F : List T) :
    A b x (node c t) F = {u | U (node b x) u} ×ˢ {u | U (ctx F (node c t)) u} ∪
      A b (app x (node c nil)) t F := by
  ext ⟨y, z⟩
  simp only [A, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_union]
  constructor
  · rintro ⟨t₁, t₂, h, h1, h2⟩
    cases t₁ with
    | nil =>
      rw [nil_app] at h
      subst h
      exact Or.inl ⟨by simpa using h1, h2⟩
    | node a t₁ =>
      simp only [node_app, node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨t₁, t₂, rfl, by simpa using h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨t₁, t₂, rfl, h1, h2⟩)
    · exact ⟨nil, _, rfl, by simpa using h1, h2⟩
    · exact ⟨node c t₁, t₂, rfl, by simpa using h1, h2⟩

lemma card_A {n : ℕ} (H : ∀ w, size w ≤ n → d w = (P w).eval 1) (b x t : T) (F : List T)
    (hn : size (ctx F t) ≤ n) :
    ((A b x t F).ncard : ℤ) = d (node b x) * L F (S t + dd (S t)) := by
  induction t generalizing x with
  | nil =>
    rw [A_nil, Set.ncard_prod, Nat.cast_mul, S_nil, dd_one, add_zero, ← P_nil, ← eval_P_ctx,
      ← H _ hn]
    rfl
  | node c t _ ih =>
    have e := size_ctx F t (node c t)
    have e' := size_le_ctx F (node c t)
    simp only [size_node] at e e'
    rw [A_node, Set.ncard_union_eq ?_ ((fin_U _).prod (fin_U _)) (fin_A _ _ _ _),
      Set.ncard_prod, Nat.cast_add, Nat.cast_mul, ih _ (by omega), S_split, L_add F (P _), L_C_mul,
      ← eval_P_ctx, ← H _ hn, d_snoc, ← H c (by omega)]
    · change d (node b x) * d (ctx F (node c t)) + _ = _
      ring
    · rw [Set.disjoint_left]
      rintro ⟨y, z⟩ ⟨h1, -⟩ ⟨t₁, t₂, -, h2, -⟩
      have e1 := U_size h1
      have e2 := U_size h2
      simp only [size_node, size_app] at e1 e2
      omega

lemma card_J {n : ℕ} (H : ∀ w, size w ≤ n → d w = (P w).eval 1) (a : T) (F : List T)
    (hn : size (ctx F a) ≤ n) : ((J a F).ncard : ℤ) = L F (dd (P a)) := by
  induction a generalizing F with
  | nil => rw [J_nil, P_nil, dd_one, L_zero]; simp
  | node b t ih _ =>
    have e := size_ctx F t (node b t)
    have e' := size_le_ctx F (node b t)
    simp only [size_node] at e e'
    have hb : d (node b nil) = (N (P b)).eval 1 := by
      rw [H _ (by simp only [size_node, size_nil]; omega), P_node, S_nil, one_mul]
    rw [J_node, Set.ncard_union_eq ?_ (fin_A _ _ _ _) (fin_J _ _), Nat.cast_add,
      card_A H _ _ _ _ (by omega), ih (t :: F) hn, dd_P_node, L_add F (S t * _), L_C_mul, hb, L]
    · ring
    · rw [Set.disjoint_left]
      rintro ⟨y, z⟩ ⟨t₁, t₂, -, h1, -⟩ ⟨p, c, -, h2, h3, -⟩
      have e1 := U_size h1
      have e2 := U_size h2
      have e3 := U_size h3
      simp only [size_node, size_app] at e1 e2 e3
      omega

lemma v_eq {n : ℕ} (H : ∀ w, size w ≤ n → d w = (P w).eval 1) (t : T) (hn : size t ≤ n) :
    v t = (S t).eval 1 := by
  induction t with
  | nil => simp [v_nil]
  | node a t _ ih =>
    simp only [size_node] at hn
    rw [v_node, S_node, H a (by omega), ih (by omega)]
    simp

theorem d_eq (w : T) : d w = (P w).eval 1 := by
  have key : ∀ n, ∀ w, size w ≤ n → d w = (P w).eval 1 := by
    intro n
    induction n with
    | zero => intro w hw; rw [size_eq_zero.1 (Nat.le_zero.1 hw)]; simp [d_nil]
    | succ n H =>
      intro w hw
      cases w with
      | nil => simp [d_nil]
      | node a t =>
        simp only [size_node] at hw
        rw [d_node, d_single, card_J H a [] (show size a ≤ n by omega), H a (by omega),
          v_eq H t (by omega), P_node, eval_mul, eval_N, L]
        ring
  exact key _ w le_rfl

/-! ### The Tamari side -/

/-- Generating polynomial of the maxima of the modern intervals with minimum `s`. -/
def G (s : T) : ℤ[X] := ∑ t ∈ mods s, X ^ len t

lemma sum_cuts (x : T) : ∑ t ∈ cuts x, (X : ℤ[X]) ^ len t = N (X ^ len x) := by
  induction x with
  | nil => simp [cuts, N, dd_one]
  | node a t _ ih =>
    have h1 : node (node a t) nil ∉ (cuts t).image (node a) := by
      simp only [Finset.mem_image, node.injEq, not_exists, not_and]
      rintro u hu - rfl
      obtain ⟨p, q, h, -⟩ := mem_cuts.1 hu
      exact absurd (app_eq_nil.1 h.symm).2 (by simp)
    rw [cuts, Finset.sum_insert h1, Finset.sum_image (by intro x _ y _ h; simpa using h)]
    simp only [len_node, len_nil, zero_add, pow_one, pow_succ', ← Finset.mul_sum, ih]
    simp only [N, dd_X_mul, eval_pow, eval_X, one_pow, map_one]
    ring

lemma G_nil : G nil = 1 := by simp [G, mods]

lemma G_single (l : T) : G (node l nil) = N (G l) := by
  rw [G, mods, Finset.sum_biUnion, G, N_sum]
  · exact Finset.sum_congr rfl fun x _ => sum_cuts x
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨p, q, rfl, rfl⟩ := mem_cuts.1 h1
    obtain ⟨p', q', h, rfl⟩ := mem_cuts.1 h2
    obtain ⟨rfl, rfl⟩ := snoc_inj h
    exact hxy rfl

lemma G_cons {l r : T} (hr : r ≠ nil) : G (node l r) = X * G l * G r := by
  cases r with
  | nil => exact absurd rfl hr
  | node b r =>
    rw [G, mods, ← Finset.image_uncurry_product, Finset.sum_image, Finset.sum_product, G, G,
      mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Function.uncurry, len_app, len_node, pow_add, pow_one]
      ring
    · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_mods] at h h'
      obtain ⟨rfl, h2⟩ := app_inj e
        (by simp [h.2.size_eq, h'.2.size_eq])
      simpa using h2

/-- The bijection `κ`: recursive reversal of sequences. -/
def kappa : T → T
  | nil => nil
  | node a t => app (kappa t) (node (kappa a) nil)

@[simp] lemma kappa_app (p q : T) : kappa (app p q) = app (kappa q) (kappa p) := by
  induction p with
  | nil => simp [kappa]
  | node a t _ ih => simp [kappa, ih]

@[simp] lemma kappa_kappa (w : T) : kappa (kappa w) = w := by
  induction w with
  | nil => rfl
  | node a t h1 h2 => simp [kappa, h1, h2]

/-- Multiplicative part of `G`. -/
def R : T → ℤ[X]
  | nil => 1
  | node a t => X * G a * R t

lemma R_app (p q : T) : R (app p q) = R p * R q := by
  induction p with
  | nil => simp [R]
  | node a t _ ih => simp only [node_app, R, ih]; ring

lemma G_snoc (r l : T) : G (app r (node l nil)) = R r * N (G l) := by
  induction r with
  | nil => simp [R, G_single]
  | node a t _ ih =>
    rw [node_app, G_cons (by simp [app_eq_nil]), ih, R]; ring

lemma G_kappa (w : T) : G (kappa w) = P w ∧ R (kappa w) = S w := by
  induction w with
  | nil => simp [kappa, G_nil, R]
  | node a t h1 h2 =>
    refine ⟨?_, ?_⟩
    · rw [kappa, G_snoc, h1.1, h2.2, P_node]
    · rw [kappa, R_app, R, R, h1.1, h2.2, S_node]; ring

lemma card_modern (s : T) : ({t | Modern s t}.ncard : ℤ) = (G s).eval 1 := by
  have : {t | Modern s t} = (mods s : Set T) := by ext t; simp [mem_mods]
  rw [this, Set.ncard_coe_finset, G, eval_finsetSum]
  simp

/-- **Chapoton's conjecture** on trees: the dexter upper ideal of `w` has as many elements as there
are modern intervals with minimum `κ w` in the Tamari lattice. -/
theorem card_upper_eq_card_modern (w : T) :
    {u | U w u}.ncard = {t | Modern (kappa w) t}.ncard := by
  have h := d_eq w
  rw [← (G_kappa w).1, ← card_modern, d] at h
  exact_mod_cast h

end Dexter
