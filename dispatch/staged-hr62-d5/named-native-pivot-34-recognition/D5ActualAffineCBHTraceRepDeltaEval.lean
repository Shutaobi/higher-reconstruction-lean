import D5ActualAffineCBHRepDeltaCanonicalMarked
import D5ActualAffineCBHTraceMarkedUniversal

/-! The universal δ-matrices evaluate the independent, exact
trace-parameter affine path quotient; the e0 reads are preserved.
The map is the unique homomorphism supplied by the verified initial
marked diagram. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev TraceRepCoordinate := CoordinateRing (traceParam K)

def traceRepMarked : Extended (originalCBHTraceCartanRead K) (Mat (TraceRepCoordinate K)) :=
  coordinateMarked (originalCBHTraceCartanRead K) (traceParam_eq_originalCartan K)

def traceRepPiEvaluation : TracePi K →ₐ[ActualCBHAffineTraceBase K] Mat (TraceRepCoordinate K) :=
  Classical.choose ((traceMarked_universal K) (traceRepMarked K)).exists

theorem traceRepPiEvaluation_vertex (v : Option V) :
    traceRepPiEvaluation K ((traceMarked K).E v) = E (TraceRepCoordinate K) v :=
  ((Classical.choose_spec ((traceMarked_universal K) (traceRepMarked K)).exists).1 v).trans
    (coordinateMarked_E (originalCBHTraceCartanRead K) (traceParam_eq_originalCartan K) v)

theorem traceRepPiEvaluation_none : traceRepPiEvaluation K (traceE0 K) = E (TraceRepCoordinate K) none := by
  rw [← traceMarked_extending K]
  exact traceRepPiEvaluation_vertex K none

#print axioms traceRepPiEvaluation_vertex
#print axioms traceRepPiEvaluation_none
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
