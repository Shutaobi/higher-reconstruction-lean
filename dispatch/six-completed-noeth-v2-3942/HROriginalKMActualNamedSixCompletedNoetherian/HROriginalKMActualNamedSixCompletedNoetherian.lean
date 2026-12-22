import HROriginalKMTensorFiniteTypeOfRight
import HROriginalKMOriginalArcSixChartsFiniteType
import D5ActualCompletedNoetherianInput0316

/-! Noetherianity of the actual six completed named charts, by finite type
under the literal original affine-target base change, not by re-completing
an individual chart. The sole named input is Stacks tag 0316 for the
completion of the original target. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcPairPrincipal HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalFiniteType
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

theorem actualNamedSixCompletedChart_noetherian_of_tag0316 (a : Option (Fin 5))
    (tag0316 : AdicCompletionNoetherian0316.{u}) :
    IsNoetherianRing (secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi) := by
  let q := originalSixSurfaceWhole K a
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  have h : Algebra.FiniteType (Surface c) (firstArcTensor c q) :=
    originalNamedArcCharts_finiteType_contraction K c a i hi
  letI : IsNoetherianRing (Local.BaseRing c) :=
    actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
  letI : Algebra.FiniteType (Local.BaseRing c) ((Local.BaseRing c) ⊗[Surface c] firstArcTensor c q) :=
    tensorFiniteTypeOfRight (Surface c) (Local.BaseRing c) (firstArcTensor c q) h
  exact Algebra.FiniteType.isNoetherianRing (Local.BaseRing c)
    ((Local.BaseRing c) ⊗[Surface c] firstArcTensor c q)

#print axioms actualNamedSixCompletedChart_noetherian_of_tag0316
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
