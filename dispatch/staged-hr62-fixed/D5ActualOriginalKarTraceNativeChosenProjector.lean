import D5ActualOriginalKarTracePathRead
import D5ActualOriginalOldSameUProjectorTransport

/-! The trace Cartan arrows and the structure-sheaf projector
are read through the same old chosen End comparison. This uses a
given actual marked choice on the original old model; it neither
chooses the Karmazyn bundle nor asserts an algebra isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open Moment.Transfer.Extending Moment.Transfer.Extending.AffinePresentation
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

theorem actualTracePath_nativeChosen_marks (v : Option (Fin 5)) :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualTraceEndAlgebra (U := U)
    (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U
        (D.actualTracePathToOldEnd ((traceMarked K).E v)) =
      (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U
        (D.actualOrdinaryDiagram.E v) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualTraceEndAlgebra (U := U)
  exact congrArg (fun x : End U =>
    (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U x)
    ((D.actualTracePathToOldEnd_marks).1 v)

theorem actualTracePath_nativeChosen_extending :
    letI := actualTraceEndAlgebra (U := U)
    (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U
        (D.actualTracePathToOldEnd (traceE0 K)) =
      nativeD5OriginalOldSameUTransportedProjection K D.projection ≫
        nativeD5OriginalOldSameUTransportedUnit K D.unit := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualTraceEndAlgebra (U := U)
  have h : D.actualTracePathToOldEnd (traceE0 K) = D.projection ≫ D.unit :=
    D.actualTracePathToOldEnd_extending.trans D.actualOrdinaryDiagram_reads_free
  exact (congrArg (fun x : End U =>
    (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U x) h).trans
    (nativeD5OriginalOldSameUTransported_projector K D.unit D.projection).symm

#print axioms actualTracePath_nativeChosen_marks
#print axioms actualTracePath_nativeChosen_extending
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
