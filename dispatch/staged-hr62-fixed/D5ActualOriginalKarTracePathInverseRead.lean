import D5ActualOriginalKarTracePathRead

/-! The reverse map uses the actual old Karmazyn initiality,
with the independently presented trace algebra viewed over the
same original Cartan ring via the inverse of 5013. This does
not introduce another chosen bundle or change the orientation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open Moment.Transfer.Extending Moment.Transfer.Extending.AffinePresentation

universe u
variable (K : Type u) [Field K] [CharZero K]

def actualCartanTracePathRead : OriginalParameters K →+* ActualCBHAffineTraceBase K :=
  (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv.toRingHom

def actualCartanTracePathAlgebra : Algebra (OriginalParameters K) (TracePi K) :=
  Algebra.compHom (TracePi K) (actualCartanTracePathRead K)

def actualCartanTracePathDiagram :
    letI := actualCartanTracePathAlgebra K
    Extended (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (TracePi K) :=
  Extended.scalarRestrictionOnCartan (actualCartanTracePathRead K) (traceMarked K)
    (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (fun _ => rfl)

variable {K} {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

def actualOldEndToTracePath :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    End U →ₐ[OriginalParameters K] TracePi K := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  exact Classical.choose (D.actualOrdinaryDiagram_universal (actualCartanTracePathDiagram K))

theorem actualOldEndToTracePath_marks :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualCartanTracePathAlgebra K
    let g := D.actualOldEndToTracePath
    (∀ v, g (D.actualOrdinaryDiagram.E v) = (traceMarked K).E v) ∧
    (∀ a, g (D.actualOrdinaryDiagram.X a) = (traceMarked K).X a) ∧
    g D.actualOrdinaryDiagram.U = (traceMarked K).U ∧ g D.actualOrdinaryDiagram.Z = (traceMarked K).Z := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualCartanTracePathAlgebra K
  exact (Classical.choose_spec (D.actualOrdinaryDiagram_universal (actualCartanTracePathDiagram K))).1

#print axioms actualCartanTracePathDiagram
#print axioms actualOldEndToTracePath
#print axioms actualOldEndToTracePath_marks
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
