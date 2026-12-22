import D5ActualAffineCBHTraceOrdinaryCoordinateRead
import D5ActualAffineCBHRepDeltaTestFromCoordinate
import D5ActualAffineCBHRepDeltaGaugePoint

/-! On the same ordinary scalar leg, literal specialization of a
coordinate evaluation commutes with all block-gauge test points. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u v
private theorem actualTestPointArrow_ext {R : Type u} [CommRing R] {lam : Option V → R}
    {S : Type v} [CommRing S] [Algebra R S] {x y : TestPoint lam S}
    (h : x.arrow = y.arrow) : x = y := by
  cases x with
  | mk a ha hm =>
    cases y with
    | mk b hb hn =>
      have h' : a = b := h
      subst b
      rfl

variable (K : Type u) [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]
local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K
local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  traceOriginAlgebra K (TraceOrdinaryCoordinate K)
local instance (priority := 2000) traceCoordGaugeGround : SMul K (TraceOrdinaryCoordinate K) :=
  (inferInstance : Algebra K (TraceOrdinaryCoordinate K)).toSMul
local instance (priority := 2000) traceCoordGaugeOrigin :
    SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  (inferInstance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K)).toSMul
local instance : IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryCoordinate K) :=
  traceOriginTower K (TraceOrdinaryCoordinate K)
local instance : Algebra (ActualCBHAffineTraceBase K) A := traceOriginAlgebra K A
local instance : IsScalarTower (ActualCBHAffineTraceBase K) K A := traceOriginTower K A

variable (x : TestPoint (fun _ : Option V => (0 : K)) A)

def traceOrdinaryRestrictTest : TestPoint (traceParam K) A :=
  (testPointOrdinaryCentral K (traceParam K) (traceOrdinaryOrigin_param K)).symm x

theorem traceOrdinaryRestrictTest_gauge (g : BlockGauge A) :
    traceOrdinaryRestrictTest K (gaugePoint x g) = gaugePoint (traceOrdinaryRestrictTest K x) g :=
  actualTestPointArrow_ext rfl

theorem traceOrdinaryRestrictTest_read :
    ((pointRead x).restrictScalars (ActualCBHAffineTraceBase K)).comp (traceOrdinaryCoordinateRead K) =
      pointRead (traceOrdinaryRestrictTest K x) := by
  apply coordinateHom_ext_on_actual_arrows
  intro a
  apply Matrix.ext
  intro i j
  calc
    _ = pointRead x (coordinateArrow (fun _ : Option V => (0 : K)) a i j) :=
      congrArg (pointRead x) (congrArg (fun M : Mat (TraceOrdinaryCoordinate K) => M i j)
        (traceOrdinaryCoordinateRead_arrow K a))
    _ = x.arrow a i j := congrArg (fun M : Mat A => M i j) (pointRead_arrow x a)
    _ = _ := (congrArg (fun M : Mat A => M i j) (pointRead_arrow (traceOrdinaryRestrictTest K x) a)).symm

#print axioms traceOrdinaryRestrictTest_gauge
#print axioms traceOrdinaryRestrictTest_read
end UniversalDelta
