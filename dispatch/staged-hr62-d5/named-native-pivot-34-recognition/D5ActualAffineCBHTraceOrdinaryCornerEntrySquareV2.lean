import D5ActualAffineCBHTraceOrdinaryPiEvalSquare
import D5ActualAffineCBHTraceOrdinaryCornerRead
import D5ActualAffineCBHMarkedCornerEntry
import D5ActualAffineCBHTraceRepCornerEntry

/-! The ordinary zero-moment (0,0) character is the specialization
of the exact relative character on the original extending corner.
This is a commuting diagram, not a bijectivity claim. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem ordinaryZeroPiEvaluation_extending :
    ordinaryZeroPiEvaluation K (traceOrdinaryE0 K) = E (TraceOrdinaryCoordinate K) none :=
  (congrArg (ordinaryZeroPiEvaluation K)
    (markedFromCartan_E (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K) none).symm).trans
    ((ordinaryZeroPiEvaluation_marks K).1 none)

def ordinaryZeroCornerEntry : TraceOrdinaryExtendingCorner K →ₐ[K] TraceOrdinaryCoordinate K :=
  markedCornerEntry (traceOrdinaryE0 K) (ordinaryZeroPiEvaluation K) (ordinaryZeroPiEvaluation_extending K)

local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  traceOriginAlgebra K (TraceOrdinaryCoordinate K)

theorem traceOrdinaryCornerEntry_square (a : TraceExtendingCorner K) :
    traceOrdinaryCoordinateRead K (traceRepCornerEntry K a) =
      ordinaryZeroCornerEntry K (traceOrdinaryCornerRead K a) :=
  congrArg (fun M : Mat (TraceOrdinaryCoordinate K) => M 0 0)
    (AlgHom.congr_fun (traceOrdinaryPiEvaluation_square K) a.val)

#print axioms ordinaryZeroCornerEntry
#print axioms traceOrdinaryCornerEntry_square
end UniversalDelta
