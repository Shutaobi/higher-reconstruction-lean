import D5ActualOrdinaryReciprocalLineMarkedIso
import D5ActualOrdinaryReciprocalLineBase

/-! Identify the two presentations of the marked relative P¹ *over*
the original coefficient ring, not only as unbased schemes. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (R : Type u) [CommRing R]

theorem nativeOrdinaryMarkedAffineIso_overBase :
    (nativeOrdinaryMarkedAffineIso R).inv ≫ lineAffineToBase R = nativeOrdinaryLineAffineToBase R := by
  have h : (nativeOrdinaryLinePolynomialEquiv R).symm.toRingHom.comp MvPolynomial.C =
      (Polynomial.C : R →+* Polynomial R) :=
    RingHom.ext (nativeRelativeLineToOrdinary_C R)
  simpa only [nativeOrdinaryMarkedAffineIso, exactSpecRingEquiv, lineAffineToBase, nativeOrdinaryLineAffineToBase,
    exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun f : R →+* Polynomial R => Spec.map (CommRingCat.ofHom f)) h

theorem nativeOrdinaryMarkedProjectiveIso_overBase :
    (nativeOrdinaryMarkedProjectiveIso R).hom ≫ lineToBase R = nativeOrdinaryReciprocalLineToBase R := by
  let L : Scheme.{u} := Spec (CommRingCat.of (Polynomial R))
  let C : Scheme.OpenCover.{0} (NativeOrdinaryReciprocalLine R) :=
    Scheme.Cover.mkOfCovers Bool (side L L) (nativeOrdinaryReciprocalLineIncl R)
      (nativeOrdinaryReciprocalLine_covers R) (nativeOrdinaryReciprocalLineIncl_open R)
  apply C.hom_ext
  intro b
  change nativeOrdinaryReciprocalLineIncl R b ≫
    ((nativeOrdinaryMarkedProjectiveIso R).hom ≫ lineToBase R) =
      nativeOrdinaryReciprocalLineIncl R b ≫ nativeOrdinaryReciprocalLineToBase R
  rw [← Category.assoc, nativeOrdinaryMarkedProjectiveIso_read]
  cases b with
  | false =>
    rw [nativeOrdinaryReciprocalLineToBase_left]
    change ((nativeOrdinaryMarkedAffineIso R).inv ≫ lineInclude R false) ≫ lineToBase R = _
    rw [Category.assoc, lineInclude_toBase, nativeOrdinaryMarkedAffineIso_overBase]
  | true =>
    rw [nativeOrdinaryReciprocalLineToBase_right]
    change ((nativeOrdinaryMarkedAffineIso R).inv ≫ lineInclude R true) ≫ lineToBase R = _
    rw [Category.assoc, lineInclude_toBase, nativeOrdinaryMarkedAffineIso_overBase]

#print axioms nativeOrdinaryMarkedAffineIso_overBase
#print axioms nativeOrdinaryMarkedProjectiveIso_overBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
