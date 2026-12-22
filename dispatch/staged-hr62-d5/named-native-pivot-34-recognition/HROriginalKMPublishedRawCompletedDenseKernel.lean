import HROriginalKMReducedPrincipalSchematicDensity
import HROriginalKMPublishedRawCompletedDyDenseCells
import HROriginalKMPublishedRawCompletedReducedCells

/-! The actual completed graph embedding on each original marked
affine frame is the affine schematic closure of its actual D(dy)
restriction. Reducedness uses the same chart's actual source stalks;
it is not inferred from the old dense graph or a base-change formula. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open W4Universal UniversalResidual
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedIndependentCompleted
open HROriginalKMArcSmoothCharts HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMReducedPrincipalClosure
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

/-- Literal restriction of the same ambient polynomial evaluation to
the dense principal open of this completed graph chart. -/
def publishedCompletedRawDyDenseRead (a : OriginalPublishedFrameIndex) :
    MvPolynomial (Option (Fin 4)) (Local.BaseRing c) →+*
      Localization.Away (publishedRawCompletedDyDen K c i hi a) :=
  (algebraMap (originalCompletedFiveChartRing K c i hi a)
    (Localization.Away (publishedRawCompletedDyDen K c i hi a))).comp
    (rawOriginalCompletedFiveRead K c i hi a)

theorem publishedCompletedRawDyDenseRead_kernel_of_reduced
    (a : OriginalPublishedFrameIndex) [IsReduced (originalCompletedFiveChartRing K c i hi a)] :
    RingHom.ker (publishedCompletedRawDyDenseRead K c i hi a) =
      RingHom.ker (rawOriginalCompletedFiveRead K c i hi a) :=
  reducedDensePrincipal_ker_comp_same (publishedRawCompletedDyDen K c i hi a)
    (rawOriginalCompletedFiveRead K c i hi a)
    (publishedCompletedRawDy_dense_actual_chart K c i hi a)

theorem publishedCompletedRawDyDenseRead_kernel
    (disk : FormalDiskRegular_032C_0AFS.{u}) (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u}) (tag07PX : G_Ring_07PX.{u})
    (tag0AH2 : RegularCompletion_0AH2.{u}) (tag07C1 : RegularBaseChange_07C1.{u})
    (tag0H7S : RegularAscends_0H7S.{u}) (tag00NP : RegularLocalDomain_00NP.{u})
    (a : OriginalPublishedFrameIndex) :
    RingHom.ker (publishedCompletedRawDyDenseRead K c i hi a) =
      RingHom.ker (rawOriginalCompletedFiveRead K c i hi a) := by
  letI : IsReduced (originalCompletedFiveChartRing K c i hi a) :=
    publishedCompletedRaw_reduced_of_namedInputs K c i hi disk poly
      tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP a
  exact publishedCompletedRawDyDenseRead_kernel_of_reduced K c i hi a

#print axioms publishedCompletedRawDyDenseRead_kernel_of_reduced
#print axioms publishedCompletedRawDyDenseRead_kernel
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
