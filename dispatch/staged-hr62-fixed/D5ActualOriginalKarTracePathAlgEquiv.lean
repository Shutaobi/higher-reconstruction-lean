import D5ActualOriginalKarTracePathCompositeOld
import D5ActualOriginalKarTracePathCompositeTrace

/-! Conditional on the supplied original marked Karmazyn choice,
the independent ordinary trace path algebra and its same old End
are isomorphic over the actual original Cartan ring. This is a
pointed presentation comparison, not a presentation of the whole
intrinsic spherical corner by specified polynomial coordinates. -/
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

def actualTraceOldEndAlgEquiv :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    TracePi K ≃ₐ[OriginalParameters K] End U := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  letI := actualTraceEndAlgebra (U := U)
  refine AlgEquiv.ofAlgHom D.actualTracePathToOldEndOverCartan D.actualOldEndToTracePath
    D.actualOldEnd_trace_old ?_
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun D.actualTracePath_old_trace x

theorem actualTraceOldEndAlgEquiv_marks :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    let f := D.actualTraceOldEndAlgEquiv
    (∀ v, f ((traceMarked K).E v) = D.actualOrdinaryDiagram.E v) ∧
    (∀ a, f ((traceMarked K).X a) = D.actualOrdinaryDiagram.X a) ∧
    f (traceMarked K).U = D.actualOrdinaryDiagram.U ∧ f (traceMarked K).Z = D.actualOrdinaryDiagram.Z := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  letI := actualTraceEndAlgebra (U := U)
  exact D.actualTracePathToOldEnd_marks

theorem actualTraceOldEndAlgEquiv_real_free :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    D.actualTraceOldEndAlgEquiv (traceE0 K) = D.projection ≫ D.unit := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  letI := actualTraceEndAlgebra (U := U)
  exact D.actualTracePathToOldEnd_extending.trans D.actualOrdinaryDiagram_reads_free

#print axioms actualTraceOldEndAlgEquiv
#print axioms actualTraceOldEndAlgEquiv_marks
#print axioms actualTraceOldEndAlgEquiv_real_free
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
