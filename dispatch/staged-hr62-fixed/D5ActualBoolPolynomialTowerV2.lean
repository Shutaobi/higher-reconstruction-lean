import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial

/-! Reorder the two labeled variables, keeping false as the
outer polynomial variable. No coefficient variables are
substituted or quotiented. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable (R : Type u) [CommRing R]

private def boolTowerVar : Bool → Polynomial (Polynomial R)
  | false => Polynomial.X
  | true => Polynomial.C Polynomial.X

def boolTowerForward : MvPolynomial Bool R →+* Polynomial (Polynomial R) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)).comp
      (Polynomial.C : R →+* Polynomial R))
    (boolTowerVar R)

theorem boolTowerForward_C (r : R) :
    boolTowerForward R (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ _
theorem boolTowerForward_false :
    boolTowerForward R (MvPolynomial.X false) = Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem boolTowerForward_true :
    boolTowerForward R (MvPolynomial.X true) = Polynomial.C Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

private def boolTowerInnerBack : Polynomial R →+* MvPolynomial Bool R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X true)
private def boolTowerBack : Polynomial (Polynomial R) →+* MvPolynomial Bool R :=
  Polynomial.eval₂RingHom (boolTowerInnerBack R) (MvPolynomial.X false)

private theorem boolTowerBack_CC (r : R) :
    boolTowerBack R (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r :=
  (Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_C _ _)
private theorem boolTowerBack_X :
    boolTowerBack R Polynomial.X = MvPolynomial.X false :=
  Polynomial.eval₂_X _ _
private theorem boolTowerBack_CX :
    boolTowerBack R (Polynomial.C Polynomial.X) = MvPolynomial.X true :=
  (Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_X _ _)

private theorem boolTowerBackForward :
    (boolTowerBack R).comp (boolTowerForward R) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change boolTowerBack R (boolTowerForward R (MvPolynomial.C r)) = _
    rw [boolTowerForward_C, boolTowerBack_CC, RingHom.id_apply]
  · intro b
    change boolTowerBack R (boolTowerForward R (MvPolynomial.X b)) = _
    cases b
    · rw [boolTowerForward_false, boolTowerBack_X, RingHom.id_apply]
    · rw [boolTowerForward_true, boolTowerBack_CX, RingHom.id_apply]

private theorem boolTowerForwardBack_C :
    ((boolTowerForward R).comp (boolTowerBack R)).comp
        (Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)) =
      Polynomial.C := by
  apply Polynomial.ringHom_ext
  · intro r
    change boolTowerForward R (boolTowerBack R (Polynomial.C (Polynomial.C r))) = _
    rw [boolTowerBack_CC, boolTowerForward_C]
  · change boolTowerForward R (boolTowerBack R (Polynomial.C Polynomial.X)) = _
    rw [boolTowerBack_CX, boolTowerForward_true]

private theorem boolTowerForwardBack :
    (boolTowerForward R).comp (boolTowerBack R) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun (boolTowerForwardBack_C R) a
  · change boolTowerForward R (boolTowerBack R Polynomial.X) = _
    rw [boolTowerBack_X, boolTowerForward_false, RingHom.id_apply]

def boolTowerEquiv : MvPolynomial Bool R ≃+* Polynomial (Polynomial R) :=
  RingEquiv.ofRingHom (boolTowerForward R) (boolTowerBack R)
    (boolTowerForwardBack R) (boolTowerBackForward R)

#print axioms boolTowerForward_C
#print axioms boolTowerForward_false
#print axioms boolTowerForward_true
#print axioms boolTowerEquiv
end HigherReconstruction.D5ActualAffine
end
