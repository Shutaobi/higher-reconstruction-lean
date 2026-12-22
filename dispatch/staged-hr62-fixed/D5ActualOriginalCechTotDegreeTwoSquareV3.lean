import D5ActualOriginalCechTotDTwoDOneOuterCoordinates
import D5ActualOriginalCechTotDTwoDOneMixedCoordinates
import D5ActualOriginalCechTotDegreeTwoClosedCoordinates

/-! The original D₂D₁ as an actual composite. The coordinate
calculations are imported and no native H² comparison is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotDifferentialTwo_compOne_apply
    (w : NativeD5OriginalCechTotDegreeOne K P V) :
    nativeD5OriginalCechTotDifferentialTwo K P next V
      (nativeD5OriginalCechTotDifferentialOne K P V w) = 0 :=
  nativeD5OriginalCechTotDifferentialTwo_zero_of_coordinates K P next V _
    (nativeD5OriginalCechTotDTwo_DOne_first K P V w)
    (nativeD5OriginalCechTotDTwo_DOne_mixedLeft K P V w)
    (nativeD5OriginalCechTotDTwo_DOne_mixedRight K P V w)
    (nativeD5OriginalCechTotDTwo_DOne_last K P next V w)

theorem nativeD5OriginalCechTotDifferentialTwo_compOne :
    (nativeD5OriginalCechTotDifferentialTwo K P next V).comp
      (nativeD5OriginalCechTotDifferentialOne K P V) = 0 := by
  apply AddMonoidHom.ext
  intro w
  exact nativeD5OriginalCechTotDifferentialTwo_compOne_apply K P next V w

#print axioms nativeD5OriginalCechTotDifferentialTwo_compOne_apply
#print axioms nativeD5OriginalCechTotDifferentialTwo_compOne
end HigherReconstruction.D5ActualAffine
end
