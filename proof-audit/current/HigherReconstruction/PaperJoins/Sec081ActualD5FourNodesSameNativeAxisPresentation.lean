import HigherReconstruction.PaperJoins.Sec081ActualClosedFibreLocalAxisIntersections
import HigherReconstruction.PaperJoins.Sec081ActualD5ExhaustiveIntersectionGraph

/-! The presentation data for the four actual original D5 nodes are
not arbitrary opposite-axis choices. On the first three chain
edges the same V_j chart has the two zero axes. On the fifth edge
the actual V₂ chart has the zero p-axis and translated q=1 axis.
The two local maps agree with the exact global marked components. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalPublishedNamedFibre HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

def actualD5NodeChartIndex81 (j : Fin 4) : Fin 5 :=
  if j.val < 3 then j.succ else 2

def actualD5NodeTailAxis81 (j : Fin 4) : Bool :=
  if j.val < 3 then true else false

variable (K : Type u) [Field K]

def actualD5NodeOtherValue81 (j : Fin 4) : K :=
  if j.val < 3 then 0 else 1

theorem actualD5NodeTailAxisKills81 (j : Fin 4) :
    ActualAxisKills81 K (actualD5NodeChartIndex81 j) (actualD5NodeTailAxis81 j) 0 := by
  fin_cases j
  · exact closedVRightAxis_kills K 0
  · exact closedVRightAxis_kills K 1
  · exact closedVRightAxis_kills K 2
  · exact closedVLeftAxis_kills K 2

theorem actualD5NodeHeadAxisKills81 (j : Fin 4) :
    ActualAxisKills81 K (actualD5NodeChartIndex81 j) (!(actualD5NodeTailAxis81 j))
      (actualD5NodeOtherValue81 K j) := by
  fin_cases j
  · exact closedVLeftAxis_kills K 1
  · exact closedVLeftAxis_kills K 2
  · exact closedVLeftAxis_kills K 3
  · exact closedVTranslatedTwo_kills K

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualD5NodeChartRing81 (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

theorem originalActualD5NodeTailUsesOwnAxisRead81 (j : Fin 4) :
    lineInclude K (actualD5NodeTailAxis81 j) ≫
      closedVActualComponent K c i hi (closedVReducedTreeTail j) =
    exactSpecMap (actualAxisChartRead81 K c i hi
      (actualD5NodeChartIndex81 j) (actualD5NodeTailAxis81 j) 0 (actualD5NodeTailAxisKills81 K j)) ≫
      publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (actualD5NodeChartIndex81 j)) := by
  fin_cases j
  · exact closedVChainBranchToActualFibre_right K c i hi 0
  · exact closedVChainBranchToActualFibre_right K c i hi 1
  · exact closedVChainBranchToActualFibre_right K c i hi 2
  · exact closedVChainBranchToActualFibre_left K c i hi 2

theorem originalActualD5NodeHeadUsesOwnAxisRead81 (j : Fin 4) :
    lineInclude K (!(actualD5NodeTailAxis81 j)) ≫
      closedVActualComponent K c i hi (closedVReducedTreeHead j) =
    exactSpecMap (actualAxisChartRead81 K c i hi
      (actualD5NodeChartIndex81 j) (!(actualD5NodeTailAxis81 j)) (actualD5NodeOtherValue81 K j)
      (actualD5NodeHeadAxisKills81 K j)) ≫
      publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some (actualD5NodeChartIndex81 j)) := by
  fin_cases j
  · exact closedVChainBranchToActualFibre_left K c i hi 1
  · exact closedVChainBranchToActualFibre_left K c i hi 2
  · exact closedVChainBranchToActualFibre_left K c i hi 3
  · exact closedFirstRatioComponentToActualFibre_right K c i hi

#print axioms actualD5NodeTailAxisKills81
#print axioms actualD5NodeHeadAxisKills81
#print axioms originalActualD5NodeTailUsesOwnAxisRead81
#print axioms originalActualD5NodeHeadUsesOwnAxisRead81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
