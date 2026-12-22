import D5ActualOriginalKarTracePathInverseRead

/-! Each marked map can also be read over the other scalar ring:
its underlying ring map is unchanged. The two comparisons follow
from the exact inverse equalities of the 5013 parameter equivalence. -/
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

def actualOldEndToTracePathOverTrace :
    letI := actualTraceEndAlgebra (U := U)
    End U →ₐ[ActualCBHAffineTraceBase K] TracePi K := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  letI := actualTraceEndAlgebra (U := U)
  refine { D.actualOldEndToTracePath.toRingHom with commutes' := ?_ }
  intro s
  let e := originalKMFullAffineMomentBaseAlgEquiv K
  change D.actualOldEndToTracePath (algebraMap (OriginalParameters K) (End U) (e s)) = _
  calc
    _ = algebraMap (OriginalParameters K) (TracePi K) (e s) :=
      D.actualOldEndToTracePath.commutes (e s)
    _ = algebraMap (ActualCBHAffineTraceBase K) (TracePi K) s :=
      congrArg (algebraMap (ActualCBHAffineTraceBase K) (TracePi K)) (e.symm_apply_apply s)

def actualTracePathToOldEndOverCartan :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    TracePi K →ₐ[OriginalParameters K] End U := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  letI := actualTraceEndAlgebra (U := U)
  refine { D.actualTracePathToOldEnd.toRingHom with commutes' := ?_ }
  intro b
  let e := originalKMFullAffineMomentBaseAlgEquiv K
  change D.actualTracePathToOldEnd (algebraMap (ActualCBHAffineTraceBase K) (TracePi K) (e.symm b)) = _
  calc
    _ = algebraMap (ActualCBHAffineTraceBase K) (End U) (e.symm b) :=
      D.actualTracePathToOldEnd.commutes (e.symm b)
    _ = algebraMap (OriginalParameters K) (End U) b :=
      congrArg (algebraMap (OriginalParameters K) (End U)) (e.apply_symm_apply b)

theorem actualOldEndToTracePathOverTrace_apply (x : End U) :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    letI := actualTraceEndAlgebra (U := U)
    D.actualOldEndToTracePathOverTrace x = D.actualOldEndToTracePath x := rfl

theorem actualTracePathToOldEndOverCartan_apply (x : TracePi K) :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    letI := actualTraceEndAlgebra (U := U)
    D.actualTracePathToOldEndOverCartan x = D.actualTracePathToOldEnd x := rfl

#print axioms actualOldEndToTracePathOverTrace
#print axioms actualTracePathToOldEndOverCartan
#print axioms actualOldEndToTracePathOverTrace_apply
#print axioms actualTracePathToOldEndOverCartan_apply
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
