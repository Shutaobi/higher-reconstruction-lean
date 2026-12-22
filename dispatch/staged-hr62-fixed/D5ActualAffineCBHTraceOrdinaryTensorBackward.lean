import D5ActualAffineCBHTraceOrdinaryTensorForward

/-! The other literal map is the checked ordinary path universal lift
of the right tensor inclusion with the same scalar origin. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K
local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryOriginTensor K) :=
  traceOriginAlgebra K (TraceOrdinaryOriginTensor K)
local instance (priority := 2000) : SMul (ActualCBHAffineTraceBase K) (TraceOrdinaryOriginTensor K) :=
  (traceOriginAlgebra K (TraceOrdinaryOriginTensor K)).toSMul
local instance : IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryOriginTensor K) :=
  traceOriginTower K (TraceOrdinaryOriginTensor K)

def traceOrdinaryTensorRight : TracePi K →ₐ[ActualCBHAffineTraceBase K] TraceOrdinaryOriginTensor K where
  toRingHom := (Algebra.TensorProduct.includeRight (R := ActualCBHAffineTraceBase K)
    (A := K) (B := TracePi K)).toRingHom
  commutes' r := by
    change (1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] (algebraMap _ (TracePi K) r) =
      (algebraMap (ActualCBHAffineTraceBase K) K r) ⊗ₜ[ActualCBHAffineTraceBase K] (1 : TracePi K)
    rw [show algebraMap (ActualCBHAffineTraceBase K) (TracePi K) r = r • (1 : TracePi K)
      from (by rw [Algebra.smul_def, mul_one]),
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

def traceOrdinaryTensorBackward : TraceOrdinaryPi K →ₐ[K] TraceOrdinaryOriginTensor K :=
  traceOrdinaryPathLift K (traceOrdinaryTensorRight K)

theorem traceOrdinaryTensorBackward_read (x : TracePi K) :
    traceOrdinaryTensorBackward K (traceOrdinaryPathRead K x) =
      (1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] x :=
  AlgHom.congr_fun (traceOrdinaryPathLift_comp K (traceOrdinaryTensorRight K)) x

#print axioms traceOrdinaryTensorRight
#print axioms traceOrdinaryTensorBackward_read
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
