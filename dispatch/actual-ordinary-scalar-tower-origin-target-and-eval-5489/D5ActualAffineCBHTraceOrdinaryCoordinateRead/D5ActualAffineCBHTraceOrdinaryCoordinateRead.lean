import D5ActualAffineCBHTraceOrdinaryOriginTower
import D5ActualAffineCBHRepDeltaScalarTower
import D5ActualAffineCBHTraceRepDeltaEval
import D5ActualAffineCBHRepDeltaPointRead

/-! The actual coordinate arrow from the relative representation
quotient to the literal zero-moment quotient; every original
arrow and the actual coefficient map are read back exactly. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev TraceOrdinaryCoordinate := CoordinateRing (fun _ : Option V => (0 : K))

local instance traceOrdinaryCoord_origin_field : Algebra (ActualCBHAffineTraceBase K) K :=
  traceOriginFieldAlgebra K

local instance traceOrdinaryCoord_origin_alg :
    Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  traceOriginAlgebra K (TraceOrdinaryCoordinate K)

local instance (priority := 2000) ordinaryCoordRead_coord_ground : SMul K (TraceOrdinaryCoordinate K) :=
  (inferInstance : Algebra K (TraceOrdinaryCoordinate K)).toSMul
local instance (priority := 2000) ordinaryCoordRead_coord_origin : SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  (inferInstance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K)).toSMul

local instance traceOrdinaryCoord_origin_tower :
    IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryCoordinate K) :=
  traceOriginTower K (TraceOrdinaryCoordinate K)

def ordinaryZeroCoordinatePoint :
    TestPoint (fun _ : Option V => (0 : K)) (TraceOrdinaryCoordinate K) where
  arrow := coordinateArrow (fun _ : Option V => (0 : K))
  block := coordinateArrow_block (fun _ : Option V => (0 : K))
  moment := coordinateMoment (fun _ : Option V => (0 : K))

def traceOrdinaryCoordinatePoint : TestPoint (traceParam K) (TraceOrdinaryCoordinate K) :=
  (testPointOrdinaryCentral K (traceParam K) (traceOrdinaryOrigin_param K)).symm
    (ordinaryZeroCoordinatePoint K)

def traceOrdinaryCoordinateRead :
    TraceRepCoordinate K →ₐ[ActualCBHAffineTraceBase K] TraceOrdinaryCoordinate K :=
  pointRead (traceOrdinaryCoordinatePoint K)

theorem traceOrdinaryCoordinateRead_arrow (a : Arrow) :
    (traceOrdinaryCoordinateRead K).toRingHom.mapMatrix (coordinateArrow (traceParam K) a) =
      coordinateArrow (fun _ : Option V => (0 : K)) a :=
  pointRead_arrow (traceOrdinaryCoordinatePoint K) a

theorem traceOrdinaryCoordinateRead_scalar (r : ActualCBHAffineTraceBase K) :
    traceOrdinaryCoordinateRead K (algebraMap (ActualCBHAffineTraceBase K) (TraceRepCoordinate K) r) =
      algebraMap K (TraceOrdinaryCoordinate K) (traceOrdinaryOrigin K r) :=
  (traceOrdinaryCoordinateRead K).commutes r

#print axioms traceOrdinaryCoordinateRead_arrow
#print axioms traceOrdinaryCoordinateRead_scalar
end UniversalDelta
