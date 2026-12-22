import HROriginalKMPublishedIndependentArc

/-! The independent published first arc is the actual pullback over the old
Cartan ring, not just over the old wire hypersurface. Both scalar projections
are the same as in the verified six-chart model. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentCartan

open GenericDoubleRoot Weyl Singular
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedIndependentArc
open HROriginalKMOriginalCartanBase HROriginalKMOriginalArcNativeSquares
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMPrincipalRingScheme HROriginalKMSixArcToDisk HROriginalKMSixArcWireCartesian
open HROriginalFirstWire HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev independentOldRawToCartan :=
  independentOldRawWireProjection K ≫ exactSpecMap (originalBToSurface K)

abbrev publishedIndependentArcToDisk :=
  publishedIndependentArcContraction K c i hi ≫ exactSpecMap (affineArcFromDisk c)

theorem publishedIndependentArc_overCartan_isPullback :
    IsPullback (publishedIndependentArcToOld K c i hi) (publishedIndependentArcToDisk K c i hi)
      (independentOldRawToCartan K) (originalSixDiskToCartan K c) :=
  (publishedIndependentArc_isPullback K c i hi).paste_vert
    (originalAffineTarget_arc_native_pullback c i hi)

theorem nativeToPublishedIndependentArc_reads_disk :
    (nativeToPublishedIndependentArc K c i hi).hom ≫ publishedIndependentArcToDisk K c i hi =
      originalSixArcToDisk K c := by
  change (nativeToPublishedIndependentArc K c i hi).hom ≫
    publishedIndependentArcContraction K c i hi ≫ exactSpecMap (affineArcFromDisk c) =
      originalSixArcToDisk K c
  rw [← Category.assoc, nativeToPublishedIndependentArc_reads_contraction,
    originalSixArcContraction_disk_agrees]

theorem nativeToIndependentOldRaw_reads_Cartan :
    (nativeToIndependentOldRawIso K).hom ≫ independentOldRawToCartan K = originalSixToCartan K := by
  change (nativeToIndependentOldRawIso K).hom ≫
    independentOldRawWireProjection K ≫ exactSpecMap (originalBToSurface K) = originalSixToCartan K
  rw [← Category.assoc, nativeToIndependentOldRawIso_over_wire]
  change (literalSixChartToFirst K ≫ toOriginalHypersurface K) ≫
    exactSpecMap (originalBToSurface K) =
      literalSixChartToFirst K ≫ toOriginalHypersurface K ≫ exactSpecMap (originalBToSurface K)
  exact Category.assoc _ _ _

#print axioms publishedIndependentArc_overCartan_isPullback
#print axioms nativeToPublishedIndependentArc_reads_disk
#print axioms nativeToIndependentOldRaw_reads_Cartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentCartan
