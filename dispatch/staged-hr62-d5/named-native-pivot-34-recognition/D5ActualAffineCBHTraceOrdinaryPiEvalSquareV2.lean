import D5ActualAffineCBHOrdinaryZeroPiEvaluation
import D5ActualAffineCBHTraceOrdinaryPathRead
import D5ActualAffineCBHTraceRepDeltaEvalAllReads

/-! The exact evaluation square over the ordinary trace origin,
proved on the six original projectors and all ten original arrows. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K
local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)
local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  traceOriginAlgebra K (TraceOrdinaryCoordinate K)
local instance (priority := 2000) ordinaryPiSquare_pi_ground : SMul K (TraceOrdinaryPi K) :=
  (inferInstance : Algebra K (TraceOrdinaryPi K)).toSMul
local instance (priority := 2000) ordinaryPiSquare_pi_origin : SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  (inferInstance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K)).toSMul

local instance : IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryPi K) :=
  traceOriginTower K (TraceOrdinaryPi K)
local instance (priority := 2000) ordinaryPiSquare_coord_ground : SMul K (TraceOrdinaryCoordinate K) :=
  (inferInstance : Algebra K (TraceOrdinaryCoordinate K)).toSMul
local instance (priority := 2000) ordinaryPiSquare_coord_origin : SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  (inferInstance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K)).toSMul

local instance : IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryCoordinate K) :=
  traceOriginTower K (TraceOrdinaryCoordinate K)

theorem traceOrdinaryPiEvaluation_square :
    ((traceOrdinaryCoordinateRead K).mapMatrix.comp (traceRepPiEvaluation K)) =
      ((ordinaryZeroPiEvaluation K).restrictScalars (ActualCBHAffineTraceBase K)).comp
        (traceOrdinaryPathRead K) := by
  let f : Mat (TraceRepCoordinate K) →ₐ[ActualCBHAffineTraceBase K] Mat (TraceOrdinaryCoordinate K) :=
    (traceOrdinaryCoordinateRead K).mapMatrix
  let z := ordinaryZeroPiEvaluation K
  have hm := traceOrdinaryPathRead_marks K
  have hz := ordinaryZeroPiEvaluation_marks K
  apply traceMarked_ext_on_actual_marks K
  · intro i
    calc
      _ = f (E (TraceRepCoordinate K) i) := congrArg f (traceRepPiEvaluation_vertex K i)
      _ = E (TraceOrdinaryCoordinate K) i := map_E (traceOrdinaryCoordinateRead K).toRingHom i
      _ = z ((ordinaryZeroPathMarked K).E i) := (hz.1 i).symm
      _ = _ := congrArg z (hm.1 i).symm
  · intro a
    calc
      _ = f (coordinateArrow (traceParam K) (.finite a)) :=
        congrArg f (traceRepPiEvaluation_arrow K a)
      _ = coordinateArrow (fun _ : Option V => (0 : K)) (.finite a) :=
        traceOrdinaryCoordinateRead_arrow K (.finite a)
      _ = z ((ordinaryZeroPathMarked K).X a) := (hz.2.1 a).symm
      _ = _ := congrArg z (hm.2.1 a).symm
  · calc
      _ = f (coordinateArrow (traceParam K) .out) := congrArg f (traceRepPiEvaluation_out K)
      _ = coordinateArrow (fun _ : Option V => (0 : K)) .out := traceOrdinaryCoordinateRead_arrow K .out
      _ = z (ordinaryZeroPathMarked K).U := hz.2.2.1.symm
      _ = _ := congrArg z hm.2.2.1.symm
  · calc
      _ = f (coordinateArrow (traceParam K) .back) := congrArg f (traceRepPiEvaluation_back K)
      _ = coordinateArrow (fun _ : Option V => (0 : K)) .back := traceOrdinaryCoordinateRead_arrow K .back
      _ = z (ordinaryZeroPathMarked K).Z := hz.2.2.2.symm
      _ = _ := congrArg z hm.2.2.2.symm

#print axioms traceOrdinaryPiEvaluation_square
end UniversalDelta
