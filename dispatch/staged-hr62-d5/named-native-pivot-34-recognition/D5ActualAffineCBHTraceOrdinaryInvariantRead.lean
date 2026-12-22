import D5ActualAffineCBHTraceOrdinaryGaugeTestRead
import D5ActualAffineCBHTraceRepGaugeSubalgebra

/-! Specialization carries each actual relative invariant to an
actual ordinary invariant, on the same coordinate and block tests.
Surjectivity is a separate Reynolds/base-change statement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryCoordinate K) :=
  traceOriginAlgebra K (TraceOrdinaryCoordinate K)

theorem traceOrdinaryInvariant_mem (z : gaugeInvariantSubalgebra (traceParam K)) :
    traceOrdinaryCoordinateRead K z.val ∈ gaugeInvariantSubalgebra (fun _ : Option V => (0 : K)) := by
  intro A instA algA x g
  letI : Algebra (ActualCBHAffineTraceBase K) A := traceOriginAlgebra K A
  have hr (y : TestPoint (fun _ : Option V => (0 : K)) A) :
      pointRead y (traceOrdinaryCoordinateRead K z.val) = pointRead (traceOrdinaryRestrictTest K y) z.val :=
    AlgHom.congr_fun (traceOrdinaryRestrictTest_read K y) z.val
  calc
    _ = pointRead (traceOrdinaryRestrictTest K (gaugePoint x g)) z.val := hr (gaugePoint x g)
    _ = pointRead (gaugePoint (traceOrdinaryRestrictTest K x) g) z.val := by
      rw [traceOrdinaryRestrictTest_gauge]
    _ = pointRead (traceOrdinaryRestrictTest K x) z.val := z.property A (traceOrdinaryRestrictTest K x) g
    _ = _ := (hr x).symm

def traceOrdinaryInvariantRead :
    gaugeInvariantSubalgebra (traceParam K) →+* gaugeInvariantSubalgebra (fun _ : Option V => (0 : K)) where
  toFun z := ⟨traceOrdinaryCoordinateRead K z.val, traceOrdinaryInvariant_mem K z⟩
  map_zero' := Subtype.ext (traceOrdinaryCoordinateRead K).toRingHom.map_zero
  map_one' := Subtype.ext (traceOrdinaryCoordinateRead K).toRingHom.map_one
  map_add' x y := Subtype.ext ((traceOrdinaryCoordinateRead K).toRingHom.map_add x.val y.val)
  map_mul' x y := Subtype.ext ((traceOrdinaryCoordinateRead K).toRingHom.map_mul x.val y.val)

#print axioms traceOrdinaryInvariant_mem
#print axioms traceOrdinaryInvariantRead
end UniversalDelta
