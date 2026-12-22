import D5ActualMeetEndModuleSheafAffineQC
import D5ActualOriginalSixLocalizedFaces
import D5ActualOriginalInitialSixCechOverlap

/-! Apply the genuine End-sheaf quasi-coherence to the actual old
six-chart scheme and original same-module pointwise frames. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalEndSheaf_affineQC
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a)) :
    nativeActualAffineQC (literalSixChartScheme K) (nativeActualMeetEndModuleSheaf T) :=
  nativeActualMeetEndModuleSheaf_affineQC_of_pointwise T
    (nativeActualPointwiseSplit_top_of_cover (nativeD5OriginalSixOrderedAtlas K)
      (nativeD5OriginalSixOrderedAtlas_cover K) point)

#print axioms nativeD5OriginalEndSheaf_affineQC
end HigherReconstruction.D5ActualAffine
end
