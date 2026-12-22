import HROriginalKMSixArcCartesian
import HROriginalKMSixArcContraction

/-! The same actual first arc is cartesian over the original affine
contraction as well as over Cartan. Its disk projection is the literal
composite through the independently presented affine arc contraction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcWireCartesian

open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixArcToDisk HROriginalKMSixArcCartesian
open HROriginalKMSixArcContraction HROriginalFirstWire HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare HROriginalKMOriginalArcNativeSquares
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

theorem originalSixArcContraction_disk_agrees :
    originalSixArcContraction K t i hi ≫ exactSpecMap (affineArcFromDisk t) = originalSixArcToDisk K t := by
  apply Multicoequalizer.hom_ext
  rintro ⟨a⟩
  change originalSixArcIncl K t a ≫ (originalSixArcContraction K t i hi ≫ exactSpecMap (affineArcFromDisk t)) =
    originalSixArcIncl K t a ≫ originalSixArcToDisk K t
  rw [← Category.assoc, originalSixArcContraction_reads, originalSixArcLocalContraction_reads_disk, originalSixArcToDisk_reads]
  rfl

theorem originalSixArc_global_cartesian_over_wire :
    IsPullback (originalSixArcToOld K t) (originalSixArcContraction K t i hi)
      (literalSixChartToFirst K ≫ toOriginalHypersurface K) (exactSpecMap (wireToAffineArc t i hi)) := by
  have bottom :
      IsPullback (exactSpecMap (wireToAffineArc t i hi)) (exactSpecMap (affineArcFromDisk t))
        (exactSpecMap (originalBToSurface K)) (originalSixDiskToCartan K t) :=
    originalAffineTarget_arc_native_pullback t i hi
  have outer :
      IsPullback (originalSixArcToOld K t) (originalSixArcContraction K t i hi ≫ exactSpecMap (affineArcFromDisk t))
        ((literalSixChartToFirst K ≫ toOriginalHypersurface K) ≫ exactSpecMap (originalBToSurface K))
        (originalSixDiskToCartan K t) := by
    rw [originalSixArcContraction_disk_agrees]
    simpa only [originalSixToCartan, firstWireToCartan, exactSpecMap, Category.assoc] using originalSixArc_global_cartesian K t
  exact outer.of_bot (originalSixArcContraction_original_square K t i hi).symm bottom

#print axioms originalSixArcContraction_disk_agrees
#print axioms originalSixArc_global_cartesian_over_wire

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcWireCartesian
