import Proofs.DetMain

/-!
Statement gate for the determining-number results. The statements below are fixed; the
proof modules must provide exactly these.
-/

open ZeroDivDet

example (B : Type) [BooleanRing B]
    (hat : ∀ x : B, x ≠ 0 → ∃ y : B, y ≠ 0 ∧ y ≠ x ∧ y * x = y)
    (hrig : ∀ e : B ≃+* B, ∀ x, e x = x) (m : ℕ) :
    detNum (zeroDivGraph (B × (Fin m → ZMod 2))) = (Nat.clog 2 m : ℕ∞) :=
  detNum_prod_fin B hat hrig m

example : ∃ (B : Type) (_ : BooleanRing B), Infinite B ∧
    (∀ x : B, x ≠ 0 → ∃ y : B, y ≠ 0 ∧ y ≠ x ∧ y * x = y) ∧
    (∀ e : B ≃+* B, ∀ x, e x = x) :=
  exists_rigid_atomless_booleanRing

example (k : ℕ) : ∃ (R : Type) (_ : CommRing R), Infinite R ∧ ¬ IsDomain R ∧
    detNum (zeroDivGraph R) = (k : ℕ∞) :=
  exists_infinite_detNum_eq k

#print axioms ZeroDivDet.detNum_prod_fin
#print axioms ZeroDivDet.exists_rigid_atomless_booleanRing
#print axioms ZeroDivDet.exists_infinite_detNum_eq
#print axioms ZeroDivDet.zeroDivGraphAutEquivRingAut
