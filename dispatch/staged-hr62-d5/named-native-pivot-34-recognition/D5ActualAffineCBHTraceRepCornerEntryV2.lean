import D5ActualAffineCBHTraceRepDeltaEval
import D5ActualAffineCBHRepDeltaCornerBlock

/-! The actual intrinsic extending corner maps to the literal
coordinate algebra of the universal δ-representation scheme.
We take the (0,0) entry only after proving support and multiplication.
No invariant-ring comparison or geometric endomorphism algebra enters. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem cornerEval_left (x : TraceExtendingCorner K) :
    E (TraceRepCoordinate K) none * traceRepPiEvaluation K x.val = traceRepPiEvaluation K x.val := by
  simpa only [map_mul, traceRepPiEvaluation_none] using congrArg (traceRepPiEvaluation K) x.property.1

private theorem cornerEval_right (x : TraceExtendingCorner K) :
    traceRepPiEvaluation K x.val * E (TraceRepCoordinate K) none = traceRepPiEvaluation K x.val := by
  simpa only [map_mul, traceRepPiEvaluation_none] using congrArg (traceRepPiEvaluation K) x.property.2

def traceRepCornerEntryRing : TraceExtendingCorner K →+* TraceRepCoordinate K where
  toFun x := traceRepPiEvaluation K x.val 0 0
  map_zero' := by
    change traceRepPiEvaluation K (0 : TracePi K) 0 0 = 0
    simp only [map_zero, Matrix.zero_apply]
  map_one' := by
    change traceRepPiEvaluation K (1 : TraceExtendingCorner K).val 0 0 = 1
    calc
      _ = E (TraceRepCoordinate K) none 0 0 :=
        congrArg (fun M : Mat (TraceRepCoordinate K) => M 0 0)
          ((congrArg (traceRepPiEvaluation K) (traceExtendingCorner_one_val K)).trans (traceRepPiEvaluation_none K))
      _ = _ := Matrix.single_apply_same 0 0 _
  map_add' x y := by
    change traceRepPiEvaluation K (x.val + y.val) 0 0 =
      traceRepPiEvaluation K x.val 0 0 + traceRepPiEvaluation K y.val 0 0
    let f : TracePi K →ₐ[ActualCBHAffineTraceBase K] Mat (TraceRepCoordinate K) :=
      traceRepPiEvaluation K
    change f (x.val + y.val) 0 0 = f x.val 0 0 + f y.val 0 0
    have h : f (x.val + y.val) = f x.val + f y.val := f.toRingHom.map_add x.val y.val
    exact congrArg (fun M : Mat (TraceRepCoordinate K) => M 0 0) h
  map_mul' x y := by
    change traceRepPiEvaluation K (x.val * y.val) 0 0 =
      traceRepPiEvaluation K x.val 0 0 * traceRepPiEvaluation K y.val 0 0
    rw [map_mul]
    exact extendingMatrix_entry_mul (traceRepPiEvaluation K y.val) (cornerEval_left K x) (cornerEval_right K x)

theorem traceRepCornerEntryRing_scalar (a : ActualCBHAffineTraceBase K) :
    traceRepCornerEntryRing K (algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K) a) =
      algebraMap (ActualCBHAffineTraceBase K) (TraceRepCoordinate K) a := by
  change traceRepPiEvaluation K ((algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K) a).val) 0 0 = _
  rw [traceExtendingCorner_algebraMap_val, map_mul, (traceRepPiEvaluation K).commutes, traceRepPiEvaluation_none]
  exact extendingMatrix_scalar_entry a

def traceRepCornerEntry : TraceExtendingCorner K →ₐ[ActualCBHAffineTraceBase K] TraceRepCoordinate K :=
  ⟨traceRepCornerEntryRing K, traceRepCornerEntryRing_scalar K⟩

#print axioms traceRepCornerEntryRing
#print axioms traceRepCornerEntryRing_scalar
#print axioms traceRepCornerEntry
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
