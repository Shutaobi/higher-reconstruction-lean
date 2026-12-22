import D5ActualCentralCutNamedBase
import HROriginalKMOriginalArcNativeSquares
import HigherReconstruction.HDModel

/-! The original completed chart on the literal t=0 fibre of the
published contraction. This pulls back the entire completed chart
by the named R_c → R_0, not by κ(m_c) or any field replacement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartCentralCut
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open Moment.Transfer.GeometryMap.Reduction
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMNativeSpecPushout
universe u
variable {K E : Type u} [Field K] [CharZero K] [CommRing E]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1)

abbrev originalCompletedCentralChartRing :=
  ActualCentralCutRing ((completedTargetToSecondArcTensor c q i hi) (Local.time c))

def originalCompletedCentralChartScalar :
    centralRing K →+* originalCompletedCentralChartRing c q i hi :=
  actualCentralCutNamedScalar (timeMap c) (completedTargetToSecondArcTensor c q i hi)

def originalCompletedCentralChartProjection :
    secondCompletedArcTensor c q i hi →+* originalCompletedCentralChartRing c q i hi :=
  actualCentralCutMap ((completedTargetToSecondArcTensor c q i hi) (Local.time c))

theorem originalCompletedCentralChartScalar_reads (x : Local.BaseRing c) :
    originalCompletedCentralChartScalar c q i hi ((timeMap c).q x) =
      originalCompletedCentralChartProjection c q i hi ((completedTargetToSecondArcTensor c q i hi) x) :=
  actualCentralCutNamedScalar_reads (timeMap c) (completedTargetToSecondArcTensor c q i hi) x

theorem originalCompletedCentralChart_isPushout :
    IsPushout (CommRingCat.ofHom (timeMap c).q)
      (CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi))
      (CommRingCat.ofHom (originalCompletedCentralChartScalar c q i hi))
      (CommRingCat.ofHom (originalCompletedCentralChartProjection c q i hi)) :=
  actualCentralCutNamed_ring_pushout (timeMap c) (completedTargetToSecondArcTensor c q i hi)

theorem originalCompletedCentralChart_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (originalCompletedCentralChartProjection c q i hi)))
      (Spec.map (CommRingCat.ofHom (originalCompletedCentralChartScalar c q i hi)))
      (Spec.map (CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi)))
      (Spec.map (CommRingCat.ofHom (timeMap c).q)) :=
  nativeSpec_of_ring_pushout (originalCompletedCentralChart_isPushout c q i hi)

#print axioms originalCompletedCentralChartScalar_reads
#print axioms originalCompletedCentralChart_isPushout
#print axioms originalCompletedCentralChart_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartCentralCut
end
