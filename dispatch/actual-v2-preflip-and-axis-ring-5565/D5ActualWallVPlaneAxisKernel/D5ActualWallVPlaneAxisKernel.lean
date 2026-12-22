import D5ActualWallVPlaneAxisMap
import D5ActualWallPrincipalKernelConjugate
import D5ActualWallMonicPolynomialAxis
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The literal V plane cut is principal regular. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {S : Type u} [CommRing S] (b : S)

private theorem actualWallVPlaneAxisGenerator_overIter :
    actualWallBoolIterEquiv S ((MvPolynomial.X true : MvPolynomial Bool S) - (1 : MvPolynomial Bool S)) =
      Polynomial.X - Polynomial.C (1 : Polynomial S) := by
  let e := actualWallBoolIterEquiv S
  calc
    e ((MvPolynomial.X true : MvPolynomial Bool S) - (1 : MvPolynomial Bool S)) = e (MvPolynomial.X true) - e 1 :=
      map_sub e _ _
    _ = _ := congrArg₂ (fun x y : Polynomial (Polynomial S) => x-y)
      (actualWallBoolIterEquiv_true S) ((map_one e).trans (map_one Polynomial.C).symm)

theorem actualWallVPlaneAxisMap_ker :
    RingHom.ker (actualWallVPlaneAxisMap b) =
      Ideal.span {((MvPolynomial.X true : MvPolynomial Bool S) - (1 : MvPolynomial Bool S))} := by
  let e := actualWallBoolIterEquiv S
  let r : MvPolynomial Bool S := (MvPolynomial.X true : MvPolynomial Bool S) - (1 : MvPolynomial Bool S)
  let v := Polynomial.evalRingHom (1 : Polynomial S)
  let t := actualWallPolynomialTranslate b
  let f := t.toRingHom.comp v
  have h0 : RingHom.ker f = RingHom.ker v := by
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker]
    change t (v p) = 0 ↔ v p = 0
    constructor
    · intro h
      exact t.injective (h.trans (map_zero t).symm)
    · intro h
      rw [h,map_zero]
  have hh : e r = Polynomial.X - Polynomial.C (1 : Polynomial S) :=
    actualWallVPlaneAxisGenerator_overIter (S := S)
  have hf : RingHom.ker f = Ideal.span {e r} :=
    (h0.trans (actualWallAxisEval_ker (1 : Polynomial S))).trans
      (congrArg (fun Z : Polynomial (Polynomial S) => Ideal.span ({Z} : Set _)) hh.symm)
  exact actualWallPrincipalKernel_conjugate e f r hf

theorem actualWallVPlaneAxisMap_surjective : Function.Surjective (actualWallVPlaneAxisMap b) :=
  (actualWallPolynomialTranslate b).surjective.comp
    ((actualWallAxisEval_surjective (1 : Polynomial S)).comp (actualWallBoolIterEquiv S).surjective)

theorem actualWallVPlaneAxis_regular : IsLeftRegular ((MvPolynomial.X true : MvPolynomial Bool S) - (1 : MvPolynomial Bool S)) := by
  let e := actualWallBoolIterEquiv S
  let r : MvPolynomial Bool S := (MvPolynomial.X true : MvPolynomial Bool S) - (1 : MvPolynomial Bool S)
  have hh : e r = Polynomial.X - Polynomial.C (1 : Polynomial S) :=
    actualWallVPlaneAxisGenerator_overIter (S := S)
  exact actualWallPrincipalRegular_conjugate e r
    (hh.symm ▸ (actualWallAxisEval_regular (1 : Polynomial S)).left)

#print axioms actualWallVPlaneAxisMap_ker
#print axioms actualWallVPlaneAxisMap_surjective
#print axioms actualWallVPlaneAxis_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
