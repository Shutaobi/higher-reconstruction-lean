import D5ActualWallBoolIter
import D5ActualWallPolynomialTranslate

/-! On the native plus-wall two-variable plane the curve has q=1.
Keep the actual p-coordinate translation v+b₂ independent of this
monic cut, and preserve every wall coefficient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial
universe u
variable {S : Type u} [CommRing S] (b : S)

def actualWallVPlaneAxisMap : MvPolynomial Bool S →+* Polynomial S :=
  (actualWallPolynomialTranslate b).toRingHom.comp
    ((Polynomial.evalRingHom (1 : Polynomial S)).comp (actualWallBoolIterEquiv S).toRingHom)

theorem actualWallVPlaneAxisMap_C (a : S) :
    actualWallVPlaneAxisMap b (MvPolynomial.C a) = Polynomial.C a := by
  change actualWallPolynomialTranslate b ((actualWallBoolIterEquiv S (MvPolynomial.C a)).eval (1 : Polynomial S)) = _
  rw [actualWallBoolIterEquiv_C, Polynomial.eval_C, actualWallPolynomialTranslate_C]

theorem actualWallVPlaneAxisMap_p :
    actualWallVPlaneAxisMap b (MvPolynomial.X false) = Polynomial.X + Polynomial.C b := by
  change actualWallPolynomialTranslate b ((actualWallBoolIterEquiv S (MvPolynomial.X false)).eval (1 : Polynomial S)) = _
  rw [actualWallBoolIterEquiv_false, Polynomial.eval_C, actualWallPolynomialTranslate_X]

theorem actualWallVPlaneAxisMap_q :
    actualWallVPlaneAxisMap b (MvPolynomial.X true) = 1 := by
  change actualWallPolynomialTranslate b ((actualWallBoolIterEquiv S (MvPolynomial.X true)).eval (1 : Polynomial S)) = _
  rw [actualWallBoolIterEquiv_true, Polynomial.eval_X, map_one]

#print axioms actualWallVPlaneAxisMap_C
#print axioms actualWallVPlaneAxisMap_p
#print axioms actualWallVPlaneAxisMap_q
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
