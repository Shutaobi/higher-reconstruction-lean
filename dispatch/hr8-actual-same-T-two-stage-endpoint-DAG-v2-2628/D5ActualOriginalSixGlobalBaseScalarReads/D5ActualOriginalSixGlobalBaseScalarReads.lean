import D5ActualContractionGammaHomCompSpecMap
import D5ActualOriginalSixSpecChartScalars
import D5ActualOriginalArcGammaTarget

/-! These are the same actual scalars used by the signed Ĉech row
of the first genuine scheme map and by the manuscript's wire and
disk scalar comparisons. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMSixArcContraction
open HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare HROriginalKMArcGammaTarget
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5SixToActualCartan_gamma_reads :
    nativeActualContractionGammaHom (nativeD5SixToActualCartan K) =
      originalWireGammaCartan (literalSixChartToFirst K ≫ toOriginalHypersurface K) :=
  nativeActualContractionGammaHom_compSpecMap (literalSixChartToFirst K ≫ toOriginalHypersurface K)
    (CommRingCat.ofHom (originalBToSurface K))

variable (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5SixArcToActualDisk_gamma_reads :
    nativeActualContractionGammaHom (nativeD5SixArcToActualDisk K c i hi) =
      originalArcGammaDisk c (originalSixArcContraction K c i hi) :=
  nativeActualContractionGammaHom_compSpecMap (originalSixArcContraction K c i hi)
    (CommRingCat.ofHom (affineArcFromDisk c))

#print axioms nativeD5SixToActualCartan_gamma_reads
#print axioms nativeD5SixArcToActualDisk_gamma_reads
end HigherReconstruction.D5ActualAffine
end
