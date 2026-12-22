import D5ActualAffineCBHTraceOrdinaryTensorBackward

/-! Exact tensor inverse on pure tensors, and inverse on the ordinary
quotient by the verified path universal property. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K
local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)
local instance : IsScalarTower (ActualCBHAffineTraceBase K) K (TraceOrdinaryPi K) :=
  traceOriginTower K (TraceOrdinaryPi K)

theorem traceOrdinaryTensor_forward_comp_backward :
    (traceOrdinaryTensorForward K).comp (traceOrdinaryTensorBackward K) =
      AlgHom.id K (TraceOrdinaryPi K) := by
  apply (traceOrdinaryPathUniversal K (traceOrdinaryPathRead K)).unique
  · apply AlgHom.ext
    intro x
    change traceOrdinaryTensorForward K
      (traceOrdinaryTensorBackward K (traceOrdinaryPathRead K x)) = traceOrdinaryPathRead K x
    rw [traceOrdinaryTensorBackward_read, traceOrdinaryTensorForward_one]
  · apply AlgHom.ext
    intro x
    rfl

theorem traceOrdinaryTensor_backward_leftInverse :
    Function.LeftInverse (traceOrdinaryTensorBackward K) (traceOrdinaryTensorForward K) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x =>
    rw [traceOrdinaryTensorForward_tmul, map_mul, (traceOrdinaryTensorBackward K).commutes,
      traceOrdinaryTensorBackward_read]
    change (a ⊗ₜ[ActualCBHAffineTraceBase K] (1 : TracePi K)) *
      ((1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] x) = a ⊗ₜ[ActualCBHAffineTraceBase K] x
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

def traceOrdinaryOriginTensorEquiv : TraceOrdinaryOriginTensor K ≃ₐ[K] TraceOrdinaryPi K :=
  AlgEquiv.ofAlgHom (traceOrdinaryTensorForward K) (traceOrdinaryTensorBackward K)
    (traceOrdinaryTensor_forward_comp_backward K)
    (AlgHom.ext (traceOrdinaryTensor_backward_leftInverse K))

theorem traceOrdinaryOriginTensorEquiv_one (x : TracePi K) :
    traceOrdinaryOriginTensorEquiv K ((1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] x) =
      traceOrdinaryPathRead K x :=
  traceOrdinaryTensorForward_one K x

theorem traceOrdinaryOriginTensorEquiv_symm_read (x : TracePi K) :
    (traceOrdinaryOriginTensorEquiv K).symm (traceOrdinaryPathRead K x) =
      (1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] x :=
  traceOrdinaryTensorBackward_read K x

#print axioms traceOrdinaryOriginTensorEquiv
#print axioms traceOrdinaryOriginTensorEquiv_one
#print axioms traceOrdinaryOriginTensorEquiv_symm_read
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
