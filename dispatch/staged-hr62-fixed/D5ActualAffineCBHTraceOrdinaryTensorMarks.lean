import D5ActualAffineCBHTraceOrdinaryTensorEquiv

/-! Preserve the complete original discrete affine diagram, including
the extending vertex and both extending arrows. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]
local instance : Algebra (ActualCBHAffineTraceBase K) K := traceOriginFieldAlgebra K

theorem traceOrdinaryOriginTensorEquiv_marks :
    (∀ v, traceOrdinaryOriginTensorEquiv K
      ((1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] (traceMarked K).E v) =
        (ordinaryZeroPathMarked K).E v) ∧
    (∀ a, traceOrdinaryOriginTensorEquiv K
      ((1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] (traceMarked K).X a) =
        (ordinaryZeroPathMarked K).X a) ∧
    traceOrdinaryOriginTensorEquiv K
      ((1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] (traceMarked K).U) = (ordinaryZeroPathMarked K).U ∧
    traceOrdinaryOriginTensorEquiv K
      ((1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] (traceMarked K).Z) = (ordinaryZeroPathMarked K).Z := by
  have h := traceOrdinaryPathRead_marks K
  exact ⟨fun v => (traceOrdinaryOriginTensorEquiv_one K _).trans (h.1 v),
    fun a => (traceOrdinaryOriginTensorEquiv_one K _).trans (h.2.1 a),
    (traceOrdinaryOriginTensorEquiv_one K _).trans h.2.2.1,
    (traceOrdinaryOriginTensorEquiv_one K _).trans h.2.2.2⟩

theorem traceOrdinaryOriginTensorEquiv_extending :
    traceOrdinaryOriginTensorEquiv K ((1 : K) ⊗ₜ[ActualCBHAffineTraceBase K] traceE0 K) =
      e (fun _ : Option V => (0 : K)) none :=
  (traceOrdinaryOriginTensorEquiv_one K _).trans (traceOrdinaryPathRead_extending K)

#print axioms traceOrdinaryOriginTensorEquiv_marks
#print axioms traceOrdinaryOriginTensorEquiv_extending
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
