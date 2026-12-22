import D5ActualAffineCBHTraceExtendingCorner
import D5ActualAffineCBHDeltaMatrixEvaluation

/-! The trace equation imposed on the actual coefficient quotient
is exactly the δ relation needed by the full affine D₅ matrix model.
Its extending entry witnesses faithfulness of the corner scalar, not
faithfulness of the entire corner representation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

theorem traceParam_weighted : DeltaMatrices.weightedTrace (traceParam K) = 0 := by
  have hm : actualCBHAffineTraceEquation K ∈ actualCBHAffineTraceIdeal K :=
    Ideal.subset_span (Set.mem_singleton _)
  have h : actualCBHTraceClass K (actualCBHAffineTraceEquation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [actualCBHAffineTraceEquation, map_add, actualD5FiniteTraceSum_map] at h
  change traceParam K none + actualD5FiniteTraceSum (fun j : Fin 5 => traceParam K (some j)) = 0 at h
  simpa only [DeltaMatrices.weightedTrace, actualD5FiniteTraceSum, add_assoc] using h

def traceDeltaEvaluation : TracePi K →ₐ[ActualCBHAffineTraceBase K]
    DeltaMatrices.Mat (ActualCBHAffineTraceBase K) :=
  DeltaMatrices.evaluation (traceParam K) (traceParam_weighted K)

theorem traceDeltaEvaluation_scalar_entry (a : ActualCBHAffineTraceBase K) :
    traceDeltaEvaluation K ((algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K) a).val) 0 0 = a := by
  rw [traceExtendingCorner_algebraMap_val]
  exact DeltaMatrices.evaluation_extending_scalar_entry (traceParam K) (traceParam_weighted K) a

theorem traceCorner_scalar_injective :
    Function.Injective (algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K)) := by
  intro a b h
  have hd := congrArg (fun z : TraceExtendingCorner K => traceDeltaEvaluation K z.val 0 0) h
  simpa only [traceDeltaEvaluation_scalar_entry] using hd

#print axioms traceParam_weighted
#print axioms traceDeltaEvaluation_scalar_entry
#print axioms traceCorner_scalar_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
