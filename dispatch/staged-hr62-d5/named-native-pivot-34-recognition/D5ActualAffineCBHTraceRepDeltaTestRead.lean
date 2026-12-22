import D5ActualAffineCBHTraceRepDeltaEvalAllReads
import D5ActualAffineCBHRepDeltaPointRead

/-! Universal trace-based evaluation followed by the actual coordinate
map of an arbitrary test algebra. All ten arrows and all six marks
retain their real matrix readings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u v
variable (K : Type u) [Field K] [CharZero K]
variable {S : Type v} [CommRing S] [Algebra (ActualCBHAffineTraceBase K) S]
variable (x : TestPoint (traceParam K) S)

def traceTestPiRead : TracePi K →ₐ[ActualCBHAffineTraceBase K] Mat S :=
  (pointRead x).mapMatrix.comp (traceRepPiEvaluation K)

theorem traceTestPiRead_vertex (v : Option V) :
    traceTestPiRead K x ((traceMarked K).E v) = E S v := by
  calc
    _ = (pointRead x).toRingHom.mapMatrix (E (TraceRepCoordinate K) v) :=
      congrArg ((pointRead x).toRingHom.mapMatrix : Mat (TraceRepCoordinate K) →+* Mat S)
        (traceRepPiEvaluation_vertex K v)
    _ = _ := map_E (pointRead x).toRingHom v

theorem traceTestPiRead_arrow (a : Edge) :
    traceTestPiRead K x ((traceMarked K).X a) = x.arrow (.finite a) := by
  calc
    _ = (pointRead x).toRingHom.mapMatrix (coordinateArrow (traceParam K) (.finite a)) :=
      congrArg ((pointRead x).toRingHom.mapMatrix : Mat (TraceRepCoordinate K) →+* Mat S)
        (traceRepPiEvaluation_arrow K a)
    _ = _ := pointRead_arrow x (.finite a)

theorem traceTestPiRead_out : traceTestPiRead K x (traceMarked K).U = x.arrow .out := by
  calc
    _ = (pointRead x).toRingHom.mapMatrix (coordinateArrow (traceParam K) .out) :=
      congrArg ((pointRead x).toRingHom.mapMatrix : Mat (TraceRepCoordinate K) →+* Mat S)
        (traceRepPiEvaluation_out K)
    _ = _ := pointRead_arrow x .out

theorem traceTestPiRead_back : traceTestPiRead K x (traceMarked K).Z = x.arrow .back := by
  calc
    _ = (pointRead x).toRingHom.mapMatrix (coordinateArrow (traceParam K) .back) :=
      congrArg ((pointRead x).toRingHom.mapMatrix : Mat (TraceRepCoordinate K) →+* Mat S)
        (traceRepPiEvaluation_back K)
    _ = _ := pointRead_arrow x .back

theorem traceTestPiRead_none : traceTestPiRead K x (traceE0 K) = E S none :=
  (congrArg (traceTestPiRead K x) (traceMarked_extending K).symm).trans (traceTestPiRead_vertex K x none)

#print axioms traceTestPiRead_vertex
#print axioms traceTestPiRead_arrow
#print axioms traceTestPiRead_out
#print axioms traceTestPiRead_back
#print axioms traceTestPiRead_none
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
