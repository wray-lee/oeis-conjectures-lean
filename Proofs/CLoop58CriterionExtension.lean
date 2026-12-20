module

public import Proofs.CLoop58CriterionBlocks
public import Proofs.CLoop58CriterionLinear

/-! Extension: define the extension on `D = Q × K` using Core `mul`; prove the unit,
translation bijectivity, embedding/projection homomorphisms and kernel, the forward
inclusions for the three nuclei, and, via Blocks `mixed_edges` together with Core
`mixed_pair`/`exclude`, the reverse inclusions, obtaining `HasCharacter → Realized`.

Multiplication `m = mul q (phiVal P h) (blockF A B h e q)`:
`(x,a)(y,b) = (q x y, a + phi_x b + f(x,y))`, with `phi_x = P^{h x}`.
Parameter form `realized_of_data`; instance form `realized_of_hasCharacter` supplies
`P A B` through `Linear.exists_swap_invol` and takes a linear order from a well-order. -/

@[expose] public section

namespace CLoop58.Criterion.Extension

open CLoop58.Criterion
open CLoop58.Criterion.Blocks

universe u v

variable {K : Type u} [AddCommGroup K] {Q : Type v} {e : Q} {q : Q → Q → Q}

theorem q_left_cancel (s : Steiner e q) {x y z : Q} (hc : q x y = q x z) : y = z := by
  have h2 := congrArg (q x) hc
  rwa [s.alt, s.alt] at h2

theorem q_right_cancel (s : Steiner e q) {x y z : Q} (hc : q y x = q z x) : y = z :=
  q_left_cancel s (by rw [s.comm x y, s.comm x z]; exact hc)

theorem phi_self_inv (P : K ≃+ K) (h : Q → Bool) (hPP : ∀ x, P (P x) = x)
    (x : Q) (b : K) : phiVal P h x (phiVal P h x b) = b := by
  rcases bool_cases (h x) with hx | hx
  · rw [phiVal_false P h hx, phiVal_false P h hx]
  · rw [phiVal_true P h hx, phiVal_true P h hx, hPP]

theorem unit_proof (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q]
    (P : K ≃+ K) (he : h e = false) :
    ∀ z : Q × K,
      mul q (phiVal P h) (blockF A B h e q) (e, 0) z = z ∧
      mul q (phiVal P h) (blockF A B h e q) z (e, 0) = z := by
  rintro ⟨y, b⟩
  constructor
  · refine Prod.ext ?_ ?_
    · change q e y = y; exact s.unit y
    · change (0 : K) + phiVal P h e b + blockF A B h e q e y = b
      rw [phiVal_one he, blockF_unit_left]; simp
  · refine Prod.ext ?_ ?_
    · change q y e = y; rw [s.comm y e]; exact s.unit y
    · change b + phiVal P h y 0 + blockF A B h e q y e = b
      rw [phiVal_zero, blockF_unit_right]; simp

theorem bij_proof (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q]
    (P : K ≃+ K) (hPP : ∀ x, P (P x) = x) :
    ∀ z : Q × K,
      Function.Bijective (mul q (phiVal P h) (blockF A B h e q) z) ∧
      Function.Bijective (fun y => mul q (phiVal P h) (blockF A B h e q) y z) := by
  rintro ⟨x, a⟩
  constructor
  · constructor
    · rintro ⟨y₁, b₁⟩ ⟨y₂, b₂⟩ hc
      have hprod := congrArg Prod.fst hc
      change q x y₁ = q x y₂ at hprod
      have hy : y₁ = y₂ := q_left_cancel s hprod
      have hfib := congrArg Prod.snd hc
      change a + phiVal P h x b₁ + blockF A B h e q x y₁ =
        a + phiVal P h x b₂ + blockF A B h e q x y₂ at hfib
      rw [hy] at hfib
      have hφ : phiVal P h x b₁ = phiVal P h x b₂ := by
        calc phiVal P h x b₁ = a + phiVal P h x b₁ + blockF A B h e q x y₂ - a - blockF A B h e q x y₂ := by abel
          _ = a + phiVal P h x b₂ + blockF A B h e q x y₂ - a - blockF A B h e q x y₂ := by rw [hfib]
          _ = phiVal P h x b₂ := by abel
      have hb : b₁ = b₂ := by
        have h1 := congrArg (phiVal P h x) hφ
        rw [phi_self_inv P h hPP, phi_self_inv P h hPP] at h1
        exact h1
      exact Prod.ext hy hb
    · intro t
      obtain ⟨tt, c⟩ := t
      refine ⟨(q x tt, phiVal P h x (-a + c - blockF A B h e q x (q x tt))), ?_⟩
      refine Prod.ext ?_ ?_
      · change q x (q x tt) = tt; exact s.alt x tt
      · change a + phiVal P h x (phiVal P h x (-a + c - blockF A B h e q x (q x tt))) +
            blockF A B h e q x (q x tt) = c
        rw [phi_self_inv P h hPP]
        abel
  · constructor
    · rintro ⟨y₁, b₁⟩ ⟨y₂, b₂⟩ hc
      have hprod := congrArg Prod.fst hc
      change q y₁ x = q y₂ x at hprod
      have hy : y₁ = y₂ := q_right_cancel s hprod
      have hfib := congrArg Prod.snd hc
      change b₁ + phiVal P h y₁ a + blockF A B h e q y₁ x =
        b₂ + phiVal P h y₂ a + blockF A B h e q y₂ x at hfib
      rw [hy] at hfib
      have hb : b₁ = b₂ := by
        calc b₁ = b₁ + phiVal P h y₂ a + blockF A B h e q y₂ x - phiVal P h y₂ a - blockF A B h e q y₂ x := by abel
          _ = b₂ + phiVal P h y₂ a + blockF A B h e q y₂ x - phiVal P h y₂ a - blockF A B h e q y₂ x := by rw [hfib]
          _ = b₂ := by abel
      exact Prod.ext hy hb
    · intro t
      obtain ⟨tt, c⟩ := t
      refine ⟨(q tt x, c - phiVal P h (q tt x) a - blockF A B h e q (q tt x) x), ?_⟩
      have hq : q (q tt x) x = tt := by
        rw [s.comm (q tt x) x, s.comm tt x]; exact s.alt x tt
      refine Prod.ext ?_ ?_
      · change q (q tt x) x = tt; exact hq
      · change (c - phiVal P h (q tt x) a - blockF A B h e q (q tt x) x) +
            phiVal P h (q tt x) a + blockF A B h e q (q tt x) x = c
        abel

theorem cId_proof (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q]
    (P : K ≃+ K) (hPA : P A = B) (hPB : P B = A) (hPP : ∀ x, P (P x) = x)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (hAA : A + A = 0) :
    CIdentity (mul q (phiVal P h) (blockF A B h e q)) :=
  c_identity s (fun x a b => phiVal_add P h x a b)
    (fun x y a => phiVal_mul P h hh hPP x y a) (fun a => phiVal_one he a)
    (fun x y => col_glob s A B h P hh he hPP hPA hAA x y)
    (fun y z => row_glob s A B h P hh he hPP hPA hPB hAA y z)

theorem nuc_fwd (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q]
    (P : K ≃+ K) (hPP : ∀ x, P (P x) = x)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false) :
    ∀ k : K,
      LeftN (mul q (phiVal P h) (blockF A B h e q)) (e, k) ∧
      MiddleN (mul q (phiVal P h) (blockF A B h e q)) (e, k) ∧
      RightN (mul q (phiVal P h) (blockF A B h e q)) (e, k) := by
  intro k
  have hleft : LeftN (mul q (phiVal P h) (blockF A B h e q)) (e, k) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp only [mul]
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · change q (q e x) y = q e (q x y)
      rw [s.unit x, s.unit (q x y)]
    · change k + phiVal P h e a + blockF A B h e q e x + phiVal P h (q e x) b +
          blockF A B h e q (q e x) y =
        k + phiVal P h e (a + phiVal P h x b + blockF A B h e q x y) +
          blockF A B h e q e (q x y)
      rw [s.unit x, phiVal_one he, phiVal_add, phiVal_add, blockF_unit_left,
        blockF_unit_left]
      simp [phiVal_one he]
      abel
  have hmid : MiddleN (mul q (phiVal P h) (blockF A B h e q)) (e, k) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp only [mul]
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · change q (q x e) y = q x (q e y)
      rw [s.comm x e, s.unit x, s.unit y]
    · change a + phiVal P h x k + blockF A B h e q x e + phiVal P h (q x e) b +
          blockF A B h e q (q x e) y =
        a + phiVal P h x (k + phiVal P h e b + blockF A B h e q e y) +
          blockF A B h e q x (q e y)
      rw [s.unit y, s.comm x e, s.unit x, phiVal_add, phiVal_one he, phiVal_add,
        blockF_unit_left, blockF_unit_right]
      simp [phiVal_zero]
      abel
  have hright : RightN (mul q (phiVal P h) (blockF A B h e q)) (e, k) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp only [mul]
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · change q (q x y) e = q x (q y e)
      rw [s.comm (q x y) e, s.comm y e, s.unit (q x y), s.unit y]
    · change a + phiVal P h x b + blockF A B h e q x y + phiVal P h (q x y) k +
          blockF A B h e q (q x y) e =
        a + phiVal P h x (b + phiVal P h y k + blockF A B h e q y e) +
          blockF A B h e q x (q y e)
      rw [phiVal_mul P h hh hPP, phiVal_add, phiVal_add, blockF_unit_right,
        blockF_unit_right]
      simp only [s.comm y e, s.unit y, phiVal_zero]
      abel
  exact ⟨hleft, hmid, hright⟩

/-- Reverse nucleus exclusion: every element whose quotient coordinate is nonidentity lies in none of the three nuclei. -/
theorem nuc_bwd_exclude (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q]
    (P : K ≃+ K) (hPA : P A = B) (hPP : ∀ x, P (P x) = x)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (hAA : A + A = 0) (hAB : A ≠ B) (hmt : MoreThanTwo e) (hodd : ∃ o, h o = true)
    (X : Q × K) (hX : X.1 ≠ e) :
    ¬ LeftN (mul q (phiVal P h) (blockF A B h e q)) X ∧
    ¬ MiddleN (mul q (phiVal P h) (blockF A B h e q)) X ∧
    ¬ RightN (mul q (phiVal P h) (blockF A B h e q)) X := by
  classical
  obtain ⟨x, a⟩ := X
  obtain ⟨t, hte, htne⟩ := exists_partner h hh he s hmt hodd hX
  have haddφ : ∀ x (a b : K), phiVal P h x (a + b) = phiVal P h x a + phiVal P h x b :=
    fun x a b => phiVal_add P h x a b
  have hactφ : ∀ x y (a : K), phiVal P h (q x y) a = phiVal P h x (phiVal P h y a) :=
    fun x y a => phiVal_mul P h hh hPP x y a
  rcases bool_cases (h x) with hxf | hxt
  · -- x even, partner t odd
    have htt : h t = true := by
      rcases bool_cases (h t) with htf | htt
      · simp [htf, hxf] at htne
      · exact htt
    have hxe2 : x ≠ t := fun hxt' => by rw [hxt'] at hxf; simp [htt] at hxf
    obtain ⟨hpt1, hpt2⟩ := mixed_pair s haddφ hactφ hAA hAB
      (p := x) (t := t)
      (fun a' => phiVal_false P h hxf a')
      (by rw [phiVal_true P h htt]; exact hPA)
      (mixed_edges s A B h hX hte hxe2 hxf htt hh) a 0
    exact exclude hpt1 hpt2
  · -- x odd, partner t even; swap the roles
    have htf : h t = false := by
      rcases bool_cases (h t) with htf | htt
      · exact htf
      · simp [htt, hxt] at htne
    have hte2 : t ≠ x := fun htx => by rw [htx] at htf; simp [hxt] at htf
    obtain ⟨hpt1, hpt2⟩ := mixed_pair s haddφ hactφ hAA hAB
      (p := t) (t := x)
      (fun a' => phiVal_false P h htf a')
      (by rw [phiVal_true P h hxt]; exact hPA)
      (mixed_edges s A B h hte hX hte2 htf hxt hh) 0 a
    exact exclude hpt2 hpt1

/-- Non-flexibility witness. -/
theorem nonflex_wit (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q]
    (P : K ≃+ K) (hPA : P A = B) (hPP : ∀ x, P (P x) = x)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (hAA : A + A = 0) (hAB : A ≠ B) (hmt : MoreThanTwo e) (hodd : ∃ o, h o = true) :
    ∃ X Y : Q × K, ¬ FlexAt (mul q (phiVal P h) (blockF A B h e q)) X Y := by
  classical
  obtain ⟨o, ho⟩ := hodd
  have hoe : o ≠ e := fun hov => by rw [hov, he] at ho; exact Bool.false_ne_true ho
  obtain ⟨t, hte, htne⟩ := exists_partner h hh he s hmt (⟨o, ho⟩ : ∃ o, h o = true) hoe
  have htf : h t = false := by
    rcases bool_cases (h t) with htf | htt
    · exact htf
    · simp [htt, ho] at htne
  have hte2 : t ≠ o := fun hto => by rw [hto] at htf; simp [ho] at htf
  obtain ⟨hpt1, -⟩ := mixed_pair s (fun x a b => phiVal_add P h x a b)
    (fun x y a => phiVal_mul P h hh hPP x y a) hAA hAB
    (p := t) (t := o)
    (fun a' => phiVal_false P h htf a')
    (by rw [phiVal_true P h ho]; exact hPA)
    (mixed_edges s A B h hte hoe hte2 htf ho hh) 0 0
  exact ⟨(t, 0), (o, 0), hpt1⟩

/-- Parameter form: parameterised data for HasCharacter yields Realized. -/
theorem realized_of_data (s : Steiner e q) (A B : K) (h : Q → Bool) [LinearOrder Q]
    (P : K ≃+ K)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB : A ≠ B)
    (hK : ∀ a : K, a + a = 0)
    (hPA : P A = B) (hPB : P B = A) (hPP : ∀ x, P (P x) = x)
    (hh : ∀ x y, h (q x y) = (h x != h y)) (he : h e = false)
    (hmt : MoreThanTwo e) (hodd : ∃ o, h o = true) :
    Realized K e q := by
  classical
  refine ⟨Q × K, (e, 0), mul q (phiVal P h) (blockF A B h e q),
    fun k => (e, k), Prod.fst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact unit_proof s A B h P he
  · exact bij_proof s A B h P hPP
  · exact cId_proof s A B h P hPA hPB hPP hh he (hK A)
  · exact nonflex_wit s A B h P hPA hPP hh he (hK A) hAB hmt hodd
  · intro a b hab
    have := congrArg Prod.snd hab
    exact this
  · rfl
  · intro a b
    simp only [mul]
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · change e = q e e; exact (s.unit e).symm
    · change a + b = a + phiVal P h e b + blockF A B h e q e e
      rw [phiVal_one he, blockF_unit_left]; simp
  · intro y
    exact ⟨(y, 0), rfl⟩
  · rfl
  · intro X Y
    rfl
  · rintro ⟨x, b⟩
    constructor
    · intro hx
      exact ⟨b, Prod.ext hx.symm rfl⟩
    · rintro ⟨a, ha⟩
      exact congrArg Prod.fst ha.symm
  · rintro ⟨x, a⟩
    constructor
    · constructor
      · intro hL
        by_contra hxne
        exact (nuc_bwd_exclude s A B h P hPA hPP hh he (hK A) hAB hmt hodd (x, a) hxne).1 hL
      · intro hx
        have hxe : x = e := hx
        subst hxe
        exact (nuc_fwd s A B h P hPP hh he a).1
    constructor
    · constructor
      · intro hM
        by_contra hxne
        exact (nuc_bwd_exclude s A B h P hPA hPP hh he (hK A) hAB hmt hodd (x, a) hxne).2.1 hM
      · intro hx
        have hxe : x = e := hx
        subst hxe
        exact (nuc_fwd s A B h P hPP hh he a).2.1
    · constructor
      · intro hR
        by_contra hxne
        exact (nuc_bwd_exclude s A B h P hPA hPP hh he (hK A) hAB hmt hodd (x, a) hxne).2.2 hR
      · intro hx
        have hxe : x = e := hx
        subst hxe
        exact (nuc_fwd s A B h P hPP hh he a).2.2

/-- Instance form: HasCharacter plus the elementary abelian exponent-2 nontriviality conditions yield Realized. -/
theorem realized_of_hasCharacter (hK : ∀ a : K, a + a = 0) (hK2 : MoreThanTwo (0 : K))
    (s : Steiner e q) (hmt : MoreThanTwo e) (hchar : HasCharacter e q) :
    Realized K e q := by
  obtain ⟨h, he, hodd, hh0⟩ := hchar
  have hh : ∀ x y, h (q x y) = (h x != h y) := hVal_q hh0
  obtain ⟨A, B, hA0, hB0, hAB⟩ : ∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B := by
    obtain ⟨u, v, hu, hv, huv⟩ := hK2
    exact ⟨u, v, hu, hv, huv⟩
  obtain ⟨P, hPA, hPB, hPP⟩ := Linear.exists_swap_invol hK hA0 hB0 hAB
  classical
  letI : LinearOrder Q := IsWellOrder.linearOrder WellOrderingRel
  exact realized_of_data s A B h P hA0 hB0 hAB hK hPA hPB hPP hh he hmt hodd

end CLoop58.Criterion.Extension
