import HROriginalKMActualNamedSixArcRegularity
import HROriginalKMActualNamedSixCompletedNoetherian
import HROriginalKMActualCompletedChartRegularityBoundary

/-! Actual original six named completed affine rings, with all local
hypotheses discharged except for named standard external theorem inputs.
The original scalar is Surface c → Local.BaseRing c, and the ring is
the original secondCompletedArcTensor. This is not a claim of global
scheme properness, fibre dimension or the same-tilting comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcPairPrincipal HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

theorem actualNamedSixCompletedChart_regular_of_namedInputs
    (disk : FormalDiskRegular_032C_0AFS.{u})
    (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (tag07PX : G_Ring_07PX.{u}) (tag0AH2 : RegularCompletion_0AH2.{u})
    (tag07C1 : RegularBaseChange_07C1.{u}) (tag0H7S : RegularAscends_0H7S.{u})
    (a : Option (Fin 5)) :
    RegularRing (secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi) :=
  actualCompletedChart_regular_of_namedInputs c (originalSixSurfaceWhole K a) i hi
    tag07PX tag0AH2 tag07C1 tag0H7S
    (originalNamedArcCharts_finiteType_contraction K c a i hi)
    (actualNamedSixArcChart_regular_of_namedInputs K c disk poly a)
    (actualNamedSixCompletedChart_noetherian_of_tag0316 K c i hi a tag0316)

#print axioms actualNamedSixCompletedChart_regular_of_namedInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
