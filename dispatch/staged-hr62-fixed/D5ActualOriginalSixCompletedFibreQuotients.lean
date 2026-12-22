import D5ActualClosedFibreRingPushout
import D5ActualOriginalSixCompletedClosedFibrePairIdeals

/-! The quotient square on the specified actual completed chart
holds for both the literal closed point and the t=0 family section.
The ideals are not identified. On each actual pair use its own ring
and the previously proved extension of that same closed-point ideal. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5ActualCompletedChartClosedFibre_ringIsPushout (a : Option (Fin 5)) :
    IsPushout (CommRingCat.ofHom (nativeD5ActualCompletedChartContractionRingHom K c i hi a))
      (CommRingCat.ofHom (Ideal.Quotient.mk (maximal c)))
      (CommRingCat.ofHom (Ideal.Quotient.mk (nativeD5ActualCompletedChartOriginIdeal K c i hi a)))
      (CommRingCat.ofHom (nativeActualClosedFibre_fromBase
        (nativeD5ActualCompletedChartContractionRingHom K c i hi a) (maximal c))) :=
  nativeActualClosedFibre_ringIsPushout _ _

theorem nativeD5ActualCompletedChartCentralFibre_ringIsPushout (a : Option (Fin 5)) :
    let q := nativeD5ActualCompletedChartContractionRingHom K c i hi a
    let I : Ideal (Local.BaseRing c) := Ideal.span {Local.time c}
    IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.map q I)))
      (CommRingCat.ofHom (nativeActualClosedFibre_fromBase q I)) :=
  nativeActualClosedFibre_ringIsPushout _ _

theorem nativeD5ActualCompletedPairClosedFibre_ringIsPushout (a b : Option (Fin 5)) :
    IsPushout (CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i hi))
      (CommRingCat.ofHom (Ideal.Quotient.mk (maximal c)))
      (CommRingCat.ofHom (Ideal.Quotient.mk (nativeD5ActualCompletedPairOriginIdeal K c i hi a b)))
      (CommRingCat.ofHom (nativeActualClosedFibre_fromBase
        (completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i hi) (maximal c))) :=
  nativeActualClosedFibre_ringIsPushout _ _

#print axioms nativeD5ActualCompletedChartClosedFibre_ringIsPushout
#print axioms nativeD5ActualCompletedChartCentralFibre_ringIsPushout
#print axioms nativeD5ActualCompletedPairClosedFibre_ringIsPushout
end HigherReconstruction.D5ActualAffine
end
