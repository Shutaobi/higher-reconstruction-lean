import D5ActualAffineCBHRepDeltaTestFromCoordinate
import D5ActualAffineCBHTraceOrdinaryCoordinateRead

/-! Ordinary base change of the literal matrix-moment coordinate
ring in its original arrow coordinates, as an exact universal
factorization into every commutative algebra at the origin. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u v
variable (K : Type u) [Field K] [CharZero K]
variable {S : Type v} [CommRing S] [Algebra K S]

local instance (priority := 2000) traceCoordUniversal_sourceAlgebra :
    Algebra (ActualCBHAffineTraceBase K) (TraceRepCoordinate K) :=
  inferInstance

local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K
local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  traceOriginAlgebra K (TraceOrdinaryCoordinate K)
local instance (priority := 2000) traceCoordUniversal_groundSMul : SMul K (TraceOrdinaryCoordinate K) :=
  (inferInstance : Algebra K (TraceOrdinaryCoordinate K)).toSMul
local instance (priority := 2000) traceCoordUniversal_originSMul :
    SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  (inferInstance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K)).toSMul
local instance : IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryCoordinate K) :=
  traceOriginTower K (TraceOrdinaryCoordinate K)
local instance : Algebra (ActualCBHAffineTraceBase K) S := traceOriginAlgebra K S
local instance : IsScalarTower (ActualCBHAffineTraceBase K) K S := traceOriginTower K S

variable (g : TraceRepCoordinate K →ₐ[ActualCBHAffineTraceBase K] S)

def traceOrdinaryCoordinateLift : TraceOrdinaryCoordinate K →ₐ[K] S :=
  pointRead ((testPointOrdinaryCentral K (traceParam K) (traceOrdinaryOrigin_param K))
    (testPointFromCoordinate g))

theorem traceOrdinaryCoordinateLift_arrow (a : Arrow) :
    (traceOrdinaryCoordinateLift K g).toRingHom.mapMatrix
        (coordinateArrow (fun _ : Option V => (0 : K)) a) =
      g.toRingHom.mapMatrix (coordinateArrow (traceParam K) a) :=
  pointRead_arrow
    ((testPointOrdinaryCentral K (traceParam K) (traceOrdinaryOrigin_param K))
      (testPointFromCoordinate g)) a

theorem traceOrdinaryCoordinateLift_comp :
    ((traceOrdinaryCoordinateLift K g).restrictScalars (ActualCBHAffineTraceBase K)).comp
      (traceOrdinaryCoordinateRead K) = g := by
  apply coordinateHom_ext_on_actual_arrows
  intro a
  apply Matrix.ext
  intro i j
  calc
    _ = traceOrdinaryCoordinateLift K g (traceOrdinaryCoordinateRead K (coordinateArrow (traceParam K) a i j)) := rfl
    _ = traceOrdinaryCoordinateLift K g (coordinateArrow (fun _ : Option V => (0 : K)) a i j) :=
      congrArg (traceOrdinaryCoordinateLift K g)
        (congrArg (fun M : Mat (TraceOrdinaryCoordinate K) => M i j) (traceOrdinaryCoordinateRead_arrow K a))
    _ = _ := congrArg (fun M : Mat S => M i j) (traceOrdinaryCoordinateLift_arrow K g a)

theorem traceOrdinaryCoordinateUniversal :
    ∃! f : TraceOrdinaryCoordinate K →ₐ[K] S,
      (f.restrictScalars (ActualCBHAffineTraceBase K)).comp (traceOrdinaryCoordinateRead K) = g := by
  refine ⟨traceOrdinaryCoordinateLift K g, traceOrdinaryCoordinateLift_comp K g, ?_⟩
  intro f h
  apply coordinateHom_ext_on_actual_arrows
  intro a
  apply Matrix.ext
  intro i j
  calc
    _ = f (traceOrdinaryCoordinateRead K (coordinateArrow (traceParam K) a i j)) :=
      congrArg f (congrArg (fun M : Mat (TraceOrdinaryCoordinate K) => M i j)
        (traceOrdinaryCoordinateRead_arrow K a)).symm
    _ = g (coordinateArrow (traceParam K) a i j) := AlgHom.congr_fun h _
    _ = _ := (congrArg (fun M : Mat S => M i j) (traceOrdinaryCoordinateLift_arrow K g a)).symm

#print axioms traceOrdinaryCoordinateLift_arrow
#print axioms traceOrdinaryCoordinateUniversal
end UniversalDelta
