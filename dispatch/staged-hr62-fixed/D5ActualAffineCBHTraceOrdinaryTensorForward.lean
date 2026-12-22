import D5ActualAffineCBHTraceOrdinaryPathUniversal
import HigherReconstruction.D5GeoCompletedChartTarget

/-! One side of the discrete ordinary zero-parameter comparison.
The left scalar is exactly the checked trace origin, not a completed centre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K

abbrev TraceOrdinaryOriginTensor := K ⊗[ActualCBHAffineTraceBase K] TracePi K

local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)
local instance (priority := 2000) : SMul K (TraceOrdinaryPi K) :=
  (inferInstance : Algebra K (TraceOrdinaryPi K)).toSMul
local instance (priority := 2000) : SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  (traceOriginAlgebra K (TraceOrdinaryPi K)).toSMul
local instance : IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryPi K) :=
  traceOriginTower K (TraceOrdinaryPi K)

def traceOrdinaryTensorForward : TraceOrdinaryOriginTensor K →ₐ[K] TraceOrdinaryPi K :=
  Algebra.TensorProduct.lift (Algebra.ofId K (TraceOrdinaryPi K))
    (traceOrdinaryPathRead K) (fun a v => Algebra.commutes a v)

theorem traceOrdinaryTensorForward_tmul (a : K) (x : TracePi K) :
    traceOrdinaryTensorForward K (a ⊗ₜ[ActualCBHAffineTraceBase K] x) =
      algebraMap K (TraceOrdinaryPi K) a * traceOrdinaryPathRead K x := by
  rw [traceOrdinaryTensorForward, Algebra.TensorProduct.lift_tmul] <;> rfl

theorem traceOrdinaryTensorForward_one (x : TracePi K) :
    traceOrdinaryTensorForward K ((1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] x) =
      traceOrdinaryPathRead K x := by
  rw [traceOrdinaryTensorForward_tmul, map_one, one_mul]

#print axioms traceOrdinaryTensorForward
#print axioms traceOrdinaryTensorForward_one
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
