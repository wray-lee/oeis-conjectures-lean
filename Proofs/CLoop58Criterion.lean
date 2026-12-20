module

public import Proofs.CLoop58CriterionAction
public import Proofs.CLoop58CriterionExtension

/-! Assembly of the full criterion: `Realized → HasCharacter` and `HasCharacter → Realized`.

`Realized → HasCharacter`: from Action obtain `phi : Q → (K ≃+ K)` satisfying
`phi (q x y) a = phi x (phi y a)`, `phi e a = a`, and `∃ y a, phi y a ≠ a`.
In `Multiplicative (AddAut K)` the image elements commute pairwise and are self-inverse,
so the image subgroup is an elementary abelian 2-group; separating a nonidentity element
by a functional gives `HasCharacter` (supplying the local commutative instance and the
subgroup identification outside the commutative Linear signature, with no unproved lemma
left as a parameter).

`HasCharacter → Realized`: reuse `realized_of_hasCharacter` from Extension. -/

@[expose] public section

namespace CLoop58.Criterion

open CLoop58.Criterion.Action

universe u v

variable {K : Type u} [AddCommGroup K] {Q : Type v} {e : Q} {q : Q → Q → Q}

/-- Necessity: take the `CommGroup` instance on the image subgroup (proved commutative
above), then call the commutative Linear version. `AddAut K` itself is only a `Group`;
`H`, a subgroup of `Multiplicative (AddAut K)`, receives its commutative instance as
`{ (inferInstance : Group H) with mul_comm := hHcomm }`, leaving the underlying group
structure unchanged. -/
theorem hasCharacter_of_realized (hK : ∀ a : K, a + a = 0)
    (s : Steiner e q) (hr : Realized K e q) : HasCharacter e q := by
  obtain ⟨F, phi, -, hmul, hone, ⟨y, a, hne⟩⟩ := exists_action hK s hr
  -- G = Multiplicative (AddAut K); multiplication in G corresponds to addition in AddAut.
  set G := Multiplicative (AddAut K) with hG
  -- Image subgroup H: the closure in G of the image of phi.
  set H : Subgroup G := Subgroup.closure (Set.range (fun x => Multiplicative.ofAdd (phi x))) with hH
  -- Image elements of H commute pairwise: apply image_laws in G (G is a Group).
  have hmulG : ∀ x y,
      Multiplicative.ofAdd (phi (q x y)) =
        Multiplicative.ofAdd (phi x) * Multiplicative.ofAdd (phi y) := by
    intro x y
    apply Multiplicative.toAdd.injective
    show (phi (q x y) : AddAut K) = phi x + phi y
    ext b
    simp only [AddAut.add_apply]
    exact hmul x y b
  obtain ⟨-, -, -, hcommG⟩ := image_laws s (fun x => Multiplicative.ofAdd (phi x)) hmulG
  -- H is commutative: its elements are image elements (mem_imageSubgroup), which commute pairwise.
  have hHcomm : ∀ g h : H, g * h = h * g := by
    intro g h
    obtain ⟨z₁, hz₁⟩ := Linear.mem_imageSubgroup s _ hmulG g.2
    obtain ⟨z₂, hz₂⟩ := Linear.mem_imageSubgroup s _ hmulG h.2
    apply Subtype.ext
    show (g : G) * (h : G) = (h : G) * (g : G)
    rw [← hz₁, ← hz₂]
    exact hcommG z₁ z₂
  -- Local CommGroup instance: keep the multiplicative structure, add only mul_comm.
  letI hInst : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := hHcomm }
  -- The image map into H.
  set psi : Q → H := fun x =>
    ⟨Multiplicative.ofAdd (phi x), Subgroup.subset_closure ⟨x, rfl⟩⟩ with hpsi
  have hhom : ∀ x y, psi (q x y) = psi x * psi y := by
    intro x y
    apply Subtype.ext
    show (psi (q x y) : G) = (psi x : G) * (psi y : G)
    exact hmulG x y
  have hneH : ∃ x, psi x ≠ 1 := by
    refine ⟨y, ?_⟩
    intro hcon
    apply hne
    have h1 : Multiplicative.ofAdd (phi y) = (1 : G) := congrArg Subtype.val hcon
    have h2 : phi y = (0 : AddAut K) := congrArg Multiplicative.toAdd h1
    rw [h2]
    simp
  exact Linear.hasCharacter_of_exists_nontrivial s psi hhom hneH

/-- Full criterion: `Target` is literally the four hypotheses plus `Realized ↔ HasCharacter`. -/
theorem criterion {Q : Type v} (K : Type u) [AddCommGroup K] (e : Q) (q : Q → Q → Q) :
    Target K e q := by
  intro hK _hK2 s hmt
  constructor
  · intro hr
    exact hasCharacter_of_realized hK s hr
  · intro hchar
    exact Extension.realized_of_hasCharacter hK _hK2 s hmt hchar

end CLoop58.Criterion
