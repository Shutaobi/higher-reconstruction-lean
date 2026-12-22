import D5ActualWallBoolIter
import D5ActualWallMonicPolynomialAxis
import D5ActualWallPrincipalKernelConjugate
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The actual U-plane model before localization cuts the second
coordinate, keeping u and the original scalar ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {S : Type u} [CommRing S] (b : S)

def actualWallUPlaneAxisMap : MvPolynomial Bool S →+* Polynomial S :=
  (Polynomial.evalRingHom (Polynomial.C b)).comp (actualWallBoolIterEquiv S).toRingHom

theorem actualWallUPlaneAxisMap_C (a : S) :
    actualWallUPlaneAxisMap b (MvPolynomial.C a) = Polynomial.C a := by
  change (actualWallBoolIterEquiv S (MvPolynomial.C a)).eval (Polynomial.C b) = _
  rw [actualWallBoolIterEquiv_C, Polynomial.eval_C]

theorem actualWallUPlaneAxisMap_u :
    actualWallUPlaneAxisMap b (MvPolynomial.X false) = Polynomial.X := by
  change (actualWallBoolIterEquiv S (MvPolynomial.X false)).eval (Polynomial.C b) = _
  rw [actualWallBoolIterEquiv_false, Polynomial.eval_C]

theorem actualWallUPlaneAxisMap_Z :
    actualWallUPlaneAxisMap b (MvPolynomial.X true) = Polynomial.C b := by
  change (actualWallBoolIterEquiv S (MvPolynomial.X true)).eval (Polynomial.C b) = _
  rw [actualWallBoolIterEquiv_true, Polynomial.eval_X]

theorem actualWallUPlaneAxisMap_ker :
    RingHom.ker (actualWallUPlaneAxisMap b) =
      Ideal.span ({(MvPolynomial.X true : MvPolynomial Bool S) -
        (MvPolynomial.C b : MvPolynomial Bool S)} : Set (MvPolynomial Bool S)) := by
  apply actualWallPrincipalKernel_conjugate (actualWallBoolIterEquiv S) (Polynomial.evalRingHom (Polynomial.C b))
  rw [map_sub, actualWallBoolIterEquiv_true, actualWallBoolIterEquiv_C]
  exact actualWallAxisEval_ker (Polynomial.C b)

theorem actualWallUPlaneAxisMap_surjective : Function.Surjective (actualWallUPlaneAxisMap b) :=
  (actualWallAxisEval_surjective (Polynomial.C b)).comp (actualWallBoolIterEquiv S).surjective

theorem actualWallUPlaneAxis_regular :
    IsLeftRegular ((MvPolynomial.X true : MvPolynomial Bool S) - (MvPolynomial.C b : MvPolynomial Bool S)) := by
  apply actualWallPrincipalRegular_conjugate (actualWallBoolIterEquiv S)
  rw [map_sub, actualWallBoolIterEquiv_true, actualWallBoolIterEquiv_C]
  exact (Polynomial.monic_X_sub_C (Polynomial.C b)).isRegular.left

#print axioms actualWallUPlaneAxisMap_C
#print axioms actualWallUPlaneAxisMap_u
#print axioms actualWallUPlaneAxisMap_Z
#print axioms actualWallUPlaneAxisMap_ker
#print axioms actualWallUPlaneAxisMap_surjective
#print axioms actualWallUPlaneAxis_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
