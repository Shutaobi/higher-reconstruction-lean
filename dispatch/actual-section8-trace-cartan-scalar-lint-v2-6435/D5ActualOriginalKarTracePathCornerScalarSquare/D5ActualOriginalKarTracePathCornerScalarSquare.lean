import D5ActualOriginalKarTracePathRead
import D5ActualOriginalKarTraceWireMarkedScalar

/-! Actual comparison of the two scalar paths into the same marked
old End: the intrinsically compressed trace scalar versus the
literal original Wire contraction scalar. This checks the parameter
subring, not equality on three unproved spherical generators. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open Moment.Transfer.Extending.AffinePresentation

universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)
variable (i : K) (hi : i ^ 2 = -1)

theorem actualTracePathCornerScalar_agrees (a : ActualCBHAffineTraceBase K) :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualTraceEndAlgebra (U := U)
    D.actualTracePathToOldEnd ((algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K) a).val) =
      (D.actualTraceWireCornerScalar i hi (originalCBHTraceLiteralSurfaceScalar K a)).val := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualTraceEndAlgebra (U := U)
  calc
    _ = D.actualTracePathToOldEnd (algebraMap (ActualCBHAffineTraceBase K) (TracePi K) a * traceE0 K) :=
      congrArg (fun x : TracePi K => D.actualTracePathToOldEnd x) (traceExtendingCorner_algebraMap_val K a)
    _ = algebraMap (ActualCBHAffineTraceBase K) (End U) a * D.actualOrdinaryDiagram.E none := by
      rw [map_mul, D.actualTracePathToOldEnd.commutes, D.actualTracePathToOldEnd_extending]
    _ = _ := (D.actualTraceWireCornerScalar_parameter_val i hi a).symm

theorem actualTracePathCornerOutBack_agrees :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualTraceEndAlgebra (U := U)
    D.actualTracePathToOldEnd (traceOutBackLoop K).val =
      (D.actualTraceWireCornerScalar i hi (originalCBHTraceLiteralSurfaceScalar K (traceParam K none))).val := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualTraceEndAlgebra (U := U)
  rw [traceOutBackLoop_scalar]
  exact D.actualTracePathCornerScalar_agrees i hi (traceParam K none)

#print axioms actualTracePathCornerScalar_agrees
#print axioms actualTracePathCornerOutBack_agrees
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
