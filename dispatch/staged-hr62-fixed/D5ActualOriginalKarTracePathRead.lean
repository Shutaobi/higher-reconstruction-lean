import D5ActualOriginalKarMarkedChoice
import D5ActualExtendedScalarRestrictionOnCartan
import D5ActualAffineCBHTraceMarkedUniversal
import D5GeoActualCBHTraceEquationTransport

/-! The unique map from the independent trace presentation to the
actual old chosen End. Its trace scalar dictionary is restricted
through the checked 5013 equivalence, not inferred from path labels.
The original choice of bundle and its marked presentation remain
the explicit input of 5012. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open Moment.Transfer.Extending Moment.Transfer.Extending.AffinePresentation

universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

def actualTraceEndAlgebra : Algebra (ActualCBHAffineTraceBase K) (End U) :=
  letI := nativeActualOldCartanEndAlgebra U
  Algebra.compHom (End U) (originalCBHTraceToKMRead K)

def actualTraceRebasedDiagram :
    letI := actualTraceEndAlgebra (U := U)
    Extended (originalCBHTraceCartanRead K) (End U) := by
  letI := nativeActualOldCartanEndAlgebra U
  exact Extended.scalarRestrictionOnCartan (originalCBHTraceToKMRead K) D.actualOrdinaryDiagram
    (originalCBHTraceCartanRead K) (originalCBHTraceCartanRead_toKM K)

def actualTracePathToOldEnd :
    letI := actualTraceEndAlgebra (U := U)
    TracePi K →ₐ[ActualCBHAffineTraceBase K] End U := by
  letI := actualTraceEndAlgebra (U := U)
  exact Classical.choose (traceMarked_universal K D.actualTraceRebasedDiagram)

theorem actualTracePathToOldEnd_marks :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualTraceEndAlgebra (U := U)
    let f := D.actualTracePathToOldEnd
    (∀ v, f ((traceMarked K).E v) = D.actualOrdinaryDiagram.E v) ∧
    (∀ a, f ((traceMarked K).X a) = D.actualOrdinaryDiagram.X a) ∧
    f (traceMarked K).U = D.actualOrdinaryDiagram.U ∧ f (traceMarked K).Z = D.actualOrdinaryDiagram.Z := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualTraceEndAlgebra (U := U)
  exact (Classical.choose_spec (traceMarked_universal K D.actualTraceRebasedDiagram)).1

theorem actualTracePathToOldEnd_extending :
    letI := nativeActualOldCartanEndAlgebra U
    letI := actualTraceEndAlgebra (U := U)
    D.actualTracePathToOldEnd (traceE0 K) = D.actualOrdinaryDiagram.E none := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := actualTraceEndAlgebra (U := U)
  rw [← traceMarked_extending K]
  exact (D.actualTracePathToOldEnd_marks).1 none

#print axioms actualTracePathToOldEnd
#print axioms actualTracePathToOldEnd_marks
#print axioms actualTracePathToOldEnd_extending
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
