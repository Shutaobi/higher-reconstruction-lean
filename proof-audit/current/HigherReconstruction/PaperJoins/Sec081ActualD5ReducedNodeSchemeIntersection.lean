import HigherReconstruction.PaperJoins.Sec081GenericTypedReducedNodeEquiv
import HigherReconstruction.PaperJoins.Sec081ActualD5FourNodesSameNativeAxisPresentation

/-! The reduced intersection ring for each of the four original
D5 nodes on its own native fibre chart, not only a polynomial
model or a set-theoretic intersection. A typed packet carries
the literal previously verified surjective presentation, both
actual marked axis maps and their exact preimage ideals. The
generic constructor returns the actual tensor-ring quotient
equivalence and its scalar read, with the result type inferred
from this packet rather than re-synthesizing a giant quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HigherReconstruction.PresentationIntersection
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualNativeD5NodePacketRing81 (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def originalActualD5NodePresentationPacket81 (j : Fin 4) :
    @ReducedNodePresentation81 K ‹Field K› (ClosedVField K c i hi (actualD5NodeChartIndex81 j))
      (actualNativeD5NodePacketRing81 K c i hi (actualD5NodeChartIndex81 j)) := by
  let r := actualD5NodeChartIndex81 j
  let b := actualD5NodeTailAxis81 j
  let d := actualD5NodeOtherValue81 K j
  let ha : ActualAxisKills81 K r b 0 := actualD5NodeTailAxisKills81 K j
  let hd : ActualAxisKills81 K r (!b) d := actualD5NodeHeadAxisKills81 K j
  let H := originalActualOppositeAxisPresentationIntersection81 K c i hi r b 0 d ha hd
  exact {
    P := closedVActualPolynomialRead K c i hi r
    F := actualAxisChartRead81 K c i hi r b 0 ha
    G := actualAxisChartRead81 K c i hi r (!b) d hd
    Ipoly := closedVAxisIdeal K b 0
    Jpoly := closedVAxisIdeal K (!b) d
    surj := H.2.1
    hF := H.2.2.1
    hG := H.2.2.2
    polynomialNode := H.1
  }

def originalActualD5ReducedNodeIntersection81 (j : Fin 4) :=
  @ReducedNodePresentation81.reducedIntersection K
    (ClosedVField K c i hi (actualD5NodeChartIndex81 j)) ‹Field K›
    (actualNativeD5NodePacketRing81 K c i hi (actualD5NodeChartIndex81 j))
    (originalActualD5NodePresentationPacket81 K c i hi j)

def originalActualD5ReducedNodeIntersectionScalar81 (j : Fin 4) (a : K) :=
  (originalActualD5ReducedNodeIntersection81 K c i hi j).property a

#print axioms originalActualD5NodePresentationPacket81
#print axioms originalActualD5ReducedNodeIntersection81
#print axioms originalActualD5ReducedNodeIntersectionScalar81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
